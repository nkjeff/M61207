package com.nkjeff.m61207;

import android.Manifest;
import android.app.Activity;
import android.content.ClipData;
import android.content.ContentUris;
import android.content.ContentValues;
import android.content.ContentResolver;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.database.Cursor;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Color;
import android.graphics.drawable.GradientDrawable;
import android.media.MediaMetadataRetriever;
import android.media.MediaScannerConnection;
import android.net.Uri;
import android.os.Build;
import android.os.Environment;
import android.os.Bundle;
import android.provider.MediaStore;
import android.util.Size;
import android.util.LruCache;
import android.view.Gravity;
import android.view.MotionEvent;
import android.view.View;
import android.view.ViewGroup;
import android.view.Window;
import android.widget.AbsListView;
import android.widget.BaseAdapter;
import android.widget.GridView;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.TextView;
import android.widget.Toast;

import androidx.core.content.FileProvider;

import java.io.File;
import java.io.FileOutputStream;
import java.io.FileInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.EnumSet;
import java.util.List;
import java.util.Locale;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HashSet;
import java.util.Set;
import java.util.Properties;
import java.util.UUID;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

public final class MainActivity extends Activity {
    static {
        System.loadLibrary("m61207abi");
    }

    private static final int BLACK = Color.BLACK;
    private static final int WHITE = Color.WHITE;
    private static final int FLAG_PHOTO = 1;
    private static final int FLAG_SCREENSHOT = 1 << 1;
    private static final int FLAG_VIDEO = 1 << 2;
    private static final int FLAG_RECORDING = 1 << 3;
    private static final int REQUEST_MEDIA = 61207;
    private static final int REQUEST_DELETE = 61208;
    private static final int REQUEST_TRANSFER_DELETE = 61209;

    private enum Filter {
        PHOTO(FLAG_PHOTO),
        SCREENSHOT(FLAG_SCREENSHOT),
        VIDEO(FLAG_VIDEO),
        RECORDING(FLAG_RECORDING);

        final int flag;

        Filter(int flag) {
            this.flag = flag;
        }
    }

    private static final class MediaItem {
        final Uri uri;
        final String mimeType;
        final String displayName;
        final long id;
        final long dateAdded;
        final long size;
        final int flags;
        final File internalFile;
        final String originalRelativePath;

        MediaItem(Uri uri, String mimeType, String displayName, long id,
                  long dateAdded, long size, int flags) {
            this(uri, mimeType, displayName, id, dateAdded, size, flags, null,
                    displayName, null);
        }

        MediaItem(Uri uri, String mimeType, String displayName, long id,
                  long dateAdded, long size, int flags, File internalFile) {
            this(uri, mimeType, displayName, id, dateAdded, size, flags, internalFile,
                    displayName, null);
        }

        MediaItem(Uri uri, String mimeType, String displayName, long id,
                  long dateAdded, long size, int flags, File internalFile,
                  String originalDisplayName, String originalRelativePath) {
            this.uri = uri;
            this.mimeType = mimeType;
            this.displayName = originalDisplayName;
            this.id = id;
            this.dateAdded = dateAdded;
            this.size = size;
            this.flags = flags;
            this.internalFile = internalFile;
            this.originalRelativePath = originalRelativePath;
        }
    }

    private final EnumSet<Filter> activeFilters = EnumSet.noneOf(Filter.class);
    private final ExecutorService mediaExecutor = Executors.newFixedThreadPool(2);
    // Keep every visible thumbnail request queued. DiscardOldestPolicy silently drops
    // requests when private-file decoding is slower, leaving permanent black grid cells.
    private final ExecutorService thumbnailExecutor = Executors.newFixedThreadPool(4);
    private final Set<String> thumbnailRequests =
            java.util.concurrent.ConcurrentHashMap.newKeySet();
    private volatile boolean internalThumbnailPrefetchScanComplete = true;
    private long lastInternalThumbnailCacheTrim;
    private final LruCache<String, Bitmap> thumbnailCache = new LruCache<String, Bitmap>(
            (int) Math.max(4L * 1024L * 1024L, Runtime.getRuntime().maxMemory() / 12L)) {
        @Override
        protected int sizeOf(String key, Bitmap bitmap) {
            return bitmap.getByteCount();
        }
    };
    private final List<MediaItem> allMedia = new ArrayList<>();
    private final List<MediaItem> visibleMedia = new ArrayList<>();
    private final Set<Uri> selectedUris = new HashSet<>();
    private final Set<Uri> swipeVisitedUris = new HashSet<>();

    private boolean swipeSelectionActive = false;
    private boolean swipeDragStarted = false;
    private float lastSwipeX = Float.NaN;
    private float lastSwipeY = Float.NaN;
    private float touchDownRawX = Float.NaN;
    private float touchDownRawY = Float.NaN;

    private final Runnable edgeAutoScrollRunnable = new Runnable() {
        @Override
        public void run() {
            if (!swipeSelectionActive || !swipeDragStarted || mediaGrid == null) return;

            int scrollDelta = edgeScrollDelta(lastSwipeY);
            if (scrollDelta != 0) {
                mediaGrid.scrollListBy(scrollDelta);
                // The finger may be stationary while new rows move underneath it.
                applySwipeSelectionAt(lastSwipeX, lastSwipeY);
            }
            mediaGrid.postDelayed(this, 16L);
        }
    };

    private FrameLayout root;
    private View controlsOverlay;
    private GridView mediaGrid;
    private MediaAdapter mediaAdapter;
    private final TextView[] filterCells = new TextView[4];

    private int columnCount = 5;
    private boolean sortBySize = false;
    private boolean selectionMode = false;
    private boolean internalMode = false;
    private boolean archiveMode = false;
    private boolean transferInProgress = false;
    private boolean moveProgressActive = false;
    private int moveProgressCompleted = 0;
    private int moveProgressTotal = 0;
    private long lastMoveProgressDispatch = 0L;
    private float pinchStartDistance;
    private boolean multiTouchActive;
    private boolean pinchHandled;
    private float pullStartY = Float.NaN;
    private float lastPullRawY = Float.NaN;
    private boolean pullGestureAllowed;
    private boolean pullStartedAtTop;

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        configureSystemBars();
        buildInterface();
        requestMissingPermissionsOrLoad();
    }

    private void configureSystemBars() {
        Window window = getWindow();
        window.setStatusBarColor(Color.TRANSPARENT);
        window.getDecorView().setSystemUiVisibility(
                window.getDecorView().getSystemUiVisibility()
                        | View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
                        | View.SYSTEM_UI_FLAG_LAYOUT_STABLE);
        window.setNavigationBarColor(BLACK);
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            window.setStatusBarContrastEnforced(false);
            window.setNavigationBarContrastEnforced(false);
        }
    }

    private void buildInterface() {
        root = new FrameLayout(this);
        root.setBackgroundColor(BLACK);

        mediaGrid = new GridView(this);
        mediaGrid.setNumColumns(columnCount);
        mediaGrid.setStretchMode(GridView.STRETCH_COLUMN_WIDTH);
        mediaGrid.setHorizontalSpacing(0);
        mediaGrid.setVerticalSpacing(0);
        mediaGrid.setPadding(0, 0, 0, 0);
        mediaGrid.setSelector(android.R.color.transparent);
        mediaGrid.setBackgroundColor(BLACK);
        mediaGrid.setCacheColorHint(BLACK);
        mediaGrid.setVerticalScrollBarEnabled(false);
        mediaGrid.setHorizontalScrollBarEnabled(false);
        mediaGrid.setOverScrollMode(View.OVER_SCROLL_NEVER);
        mediaAdapter = new MediaAdapter();
        mediaGrid.setAdapter(mediaAdapter);
        mediaGrid.setOnItemClickListener((parent, view, position, id) -> {
            if (position >= 0 && position < visibleMedia.size()) {
                MediaItem item = visibleMedia.get(position);
                if (selectionMode) toggleSelection(item);
                else openMedia(item);
            }
        });
        mediaGrid.setOnItemLongClickListener((parent, view, position, id) -> {
            if (position >= 0 && position < visibleMedia.size()) {
                boolean wasSelectionMode = selectionMode;
                if (!selectionMode) { selectionMode = true; selectedUris.clear(); }
                MediaItem item = visibleMedia.get(position);
                if (wasSelectionMode) {
                    if (!selectedUris.add(item.uri)) selectedUris.remove(item.uri);
                } else {
                    selectedUris.add(item.uri);
                }
                beginSwipeSelection(item, view, position);
                updateSelectionUi();
                return true;
            }
            return false;
        });
        root.addView(mediaGrid, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        LinearLayout controls = new LinearLayout(this);
        controls.setOrientation(LinearLayout.HORIZONTAL);
        controls.setGravity(Gravity.CENTER);
        controls.setBackgroundColor(Color.TRANSPARENT);

        for (int i = 0; i < Filter.values().length; i++) {
            final Filter filter = Filter.values()[i];
            TextView cell = createCell(i == 0 ? "图" : "0");
            filterCells[i] = cell;
            cell.setOnClickListener(v -> {
                if (transferInProgress) return;
                if (!activeFilters.add(filter)) activeFilters.remove(filter);
                updateFilterCells();
                applyFiltersAndSort();
            });
            cell.setOnLongClickListener(v -> {
                handleFilterLongPress(filter);
                return true;
            });
            controls.addView(cell, new LinearLayout.LayoutParams(0, dp(60), 1f));
        }

        controlsOverlay = controls;
        FrameLayout.LayoutParams controlsParams = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(60), Gravity.CENTER);
        root.addView(controls, controlsParams);

        setContentView(root);
        updateFilterCells();
        updateSelectionUi();
    }

    private void handleFilterLongPress(Filter filter) {
        if (transferInProgress) return;
        if (filter == Filter.RECORDING) {
            if (selectionMode && !selectedUris.isEmpty()) deleteSelectedMedia();
            else {
                sortBySize = !sortBySize;
                applyFiltersAndSort();
            }
            return;
        }

        if (selectionMode && !selectedUris.isEmpty()) {
            if (filter == Filter.PHOTO) {
                if (internalMode) restoreSelectedInternalMedia();
                else {
                    exitSelectionMode();
                    refreshCurrentMedia();
                }
            } else if (filter == Filter.SCREENSHOT) {
                if (archiveMode) moveSelectedInternalArchive();
                else if (!internalMode) transferSelectedMediaToInternal(false);
            } else if (filter == Filter.VIDEO) {
                if (!internalMode) transferSelectedMediaToInternal(true);
                else if (!archiveMode) moveSelectedInternalArchive();
            }
            return;
        }

        if (filter == Filter.PHOTO) {
            if (internalMode) leaveInternalMedia();
            else refreshCurrentMedia();
        } else if (filter == Filter.SCREENSHOT) {
            enterInternalMedia();
        } else if (filter == Filter.VIDEO) {
            enterInternalArchive();
        }
    }

    private void enterInternalMedia() {
        if (transferInProgress) return;
        internalMode = true;
        archiveMode = false;
        selectionMode = false;
        selectedUris.clear();
        activeFilters.clear();
        updateSelectionUi();
        loadInternalMedia();
    }

    private void enterInternalArchive() {
        if (transferInProgress) return;
        internalMode = true;
        archiveMode = true;
        selectionMode = false;
        selectedUris.clear();
        activeFilters.clear();
        updateSelectionUi();
        loadArchiveMedia();
    }

    private void leaveInternalMedia() {
        if (transferInProgress) return;
        internalMode = false;
        archiveMode = false;
        selectionMode = false;
        selectedUris.clear();
        activeFilters.clear();
        updateSelectionUi();
        loadMedia();
    }

    private void refreshCurrentMedia() {
        if (transferInProgress) return;
        if (archiveMode) loadArchiveMedia();
        else if (internalMode) loadInternalMedia();
        else loadMedia();
    }

    private void setColumnCount(int count) {
        if (columnCount == count) return;
        columnCount = count;
        mediaGrid.setNumColumns(count);
        mediaAdapter.notifyDataSetChanged();
    }

    private boolean isGridAtTop() {
        return mediaGrid != null && mediaGrid.getFirstVisiblePosition() == 0
                && (mediaGrid.getChildCount() == 0
                || mediaGrid.getChildAt(0).getTop() >= mediaGrid.getPaddingTop());
    }

    private void loadInternalMedia() {
        loadLocalMedia("private_media", true, false);
    }

    private void loadArchiveMedia() {
        if (internalMode) loadLocalMedia("internal_archive", true, true);
    }

    private void loadLocalMedia(String directoryName, boolean expectedInternalMode,
                                boolean expectedArchiveMode) {
        mediaExecutor.execute(() -> {
            ArrayList<MediaItem> loaded = readLocalMediaDirectory(directoryName);
            runOnUiThread(() -> {
                if (internalMode != expectedInternalMode || archiveMode != expectedArchiveMode) return;
                allMedia.clear();
                allMedia.addAll(loaded);
                applyFiltersAndSort();
            });
        });
    }

    private ArrayList<MediaItem> readLocalMediaDirectory(String directoryName) {
        ArrayList<MediaItem> loaded = new ArrayList<>();
        File directory = new File(getFilesDir(), directoryName);
        File[] files = directory.listFiles();
        if (files == null) return loaded;

        for (File file : files) {
            MediaItem item = readLocalMediaFile(file);
            if (item != null) loaded.add(item);
        }
        return loaded;
    }

    private MediaItem readLocalMediaFile(File file) {
        if (file == null || !file.isFile() || file.length() <= 0) return null;
        String storedName = file.getName();
        int dot = storedName.lastIndexOf('.');
        String extension = dot >= 0 && dot < storedName.length() - 1
                ? storedName.substring(dot + 1).toLowerCase(Locale.ROOT) : "";
        String mime = android.webkit.MimeTypeMap.getSingleton()
                .getMimeTypeFromExtension(extension);
        if (mime == null || (!mime.startsWith("image/") && !mime.startsWith("video/"))) return null;

        Properties metadata = readInternalMetadata(file);
        String name = metadata.getProperty("displayName", extractOriginalName(storedName));
        boolean video = mime.startsWith("video/");
        String loweredName = name.toLowerCase(Locale.ROOT);
        int flags = video
                ? (isScreenRecording(loweredName) ? FLAG_RECORDING : FLAG_VIDEO)
                : (isScreenshot(loweredName) ? FLAG_SCREENSHOT : FLAG_PHOTO);
        String relativePath = metadata.getProperty("relativePath", defaultMediaPath(video));
        try {
            Uri uri = FileProvider.getUriForFile(
                    MainActivity.this, getPackageName() + ".provider", file);
            long id = ((long) storedName.hashCode()) & 0xffffffffL;
            return new MediaItem(uri, mime, name, id,
                    file.lastModified() / 1000L, file.length(), flags,
                    file, name, relativePath);
        } catch (IllegalArgumentException ignored) {
            return null;
        }
    }

    private void startInternalThumbnailPrefetch(List<File> importedFiles) {
        if (importedFiles == null || importedFiles.isEmpty()) return;
        internalThumbnailPrefetchScanComplete = false;
        final int width = Math.max(1, getResources().getDisplayMetrics().widthPixels / 5);
        final int height = Math.max(1, Math.round(width * 16f / 9f));
        mediaExecutor.execute(() -> {
            try {
                ArrayList<MediaItem> items = new ArrayList<>();
                for (File file : importedFiles) {
                    MediaItem item = readLocalMediaFile(file);
                    if (item != null) items.add(item);
                }
                Collections.sort(items, (a, b) -> Long.compare(b.dateAdded, a.dateAdded));
                for (MediaItem item : items) {
                    requestThumbnail(item, item.uri.toString(), width, height, thumbnailExecutor);
                }
            } finally {
                internalThumbnailPrefetchScanComplete = true;
                runOnUiThread(() -> {
                    if (mediaAdapter != null) mediaAdapter.notifyDataSetChanged();
                });
            }
        });
    }

    private TextView createCell(String text) {
        TextView cell = new TextView(this);
        cell.setText(text);
        cell.setTextSize(14);
        cell.setGravity(Gravity.CENTER);
        cell.setIncludeFontPadding(false);
        cell.setSingleLine(true);
        cell.setBackgroundColor(0x99000000);
        cell.setTextColor(WHITE);
        cell.setClickable(true);
        cell.setFocusable(true);
        return cell;
    }

    private void updateFilterCells() {
        Filter[] filters = Filter.values();
        filterCells[0].setText("图");
        filterCells[1].setText(moveProgressActive
                ? String.valueOf(Math.max(0, moveProgressTotal - moveProgressCompleted))
                : String.valueOf(selectedUris.size()));
        filterCells[2].setText("视");
        filterCells[3].setText(String.valueOf(visibleMedia.size()));
        for (int i = 0; i < filters.length; i++) {
            applyCellActiveIndicator(filterCells[i], activeFilters.contains(filters[i]));
        }
    }

    private void applyCellActiveIndicator(TextView cell, boolean active) {
        cell.setTextColor(WHITE);
        cell.setForeground(null);
        if (active) {
            GradientDrawable background = new GradientDrawable();
            background.setColor(0x99000000);
            background.setStroke(Math.max(1, dp(1)), WHITE);
            cell.setBackground(background);
        } else {
            cell.setBackgroundColor(0x99000000);
        }
    }

    private void beginSwipeSelection(MediaItem startItem, View startView, int position) {
        int[] location = new int[2];
        startView.getLocationOnScreen(location);

        // Start the selection stroke at the actual finger-down point, not the tile center.
        // This keeps the first drag segment aligned with the user's gesture.
        float startX = Float.isNaN(touchDownRawX)
                ? location[0] + startView.getWidth() / 2f : touchDownRawX;
        float startY = Float.isNaN(touchDownRawY)
                ? location[1] + startView.getHeight() / 2f : touchDownRawY;

        swipeSelectionActive = true;
        swipeDragStarted = false;
        swipeVisitedUris.clear();
        swipeVisitedUris.add(startItem.uri);
        lastSwipeX = startX;
        lastSwipeY = startY;
        mediaGrid.removeCallbacks(edgeAutoScrollRunnable);
    }

    private boolean isPointInsideView(View view, float rawX, float rawY) {
        if (view == null || view.getVisibility() != View.VISIBLE) return false;
        int[] location = new int[2];
        view.getLocationOnScreen(location);
        return rawX >= location[0] && rawX < location[0] + view.getWidth()
                && rawY >= location[1] && rawY < location[1] + view.getHeight();
    }

    private int mediaPositionAt(float rawX, float rawY) {
        int[] gridLocation = new int[2];
        mediaGrid.getLocationOnScreen(gridLocation);
        return mediaGrid.pointToPosition(Math.round(rawX - gridLocation[0]),
                Math.round(rawY - gridLocation[1]));
    }

    private int edgeScrollDelta(float rawY) {
        if (Float.isNaN(rawY) || mediaGrid == null) return 0;

        int[] gridLocation = new int[2];
        mediaGrid.getLocationOnScreen(gridLocation);
        float top = gridLocation[1];
        float bottom = top + mediaGrid.getHeight();
        float edgeSize = dp(72);
        int maxStep = Math.max(2, dp(10));

        if (rawY < top + edgeSize) {
            float strength = Math.min(1f, (top + edgeSize - rawY) / edgeSize);
            return -Math.max(2, Math.round(maxStep * strength));
        }
        if (rawY > bottom - edgeSize) {
            float strength = Math.min(1f, (rawY - (bottom - edgeSize)) / edgeSize);
            return Math.max(2, Math.round(maxStep * strength));
        }
        return 0;
    }

    private void applySwipeSelectionAt(float currentX, float currentY) {
        int[] gridLocation = new int[2];
        mediaGrid.getLocationOnScreen(gridLocation);

        float startX = Float.isNaN(lastSwipeX) ? currentX : lastSwipeX;
        float startY = Float.isNaN(lastSwipeY) ? currentY : lastSwipeY;
        float distance = (float) Math.hypot(currentX - startX, currentY - startY);
        int sampleSpacing = Math.max(1, dp(8));
        int steps = Math.max(1, Math.min(240, (int) Math.ceil(distance / sampleSpacing)));

        for (int i = 1; i <= steps; i++) {
            float fraction = i / (float) steps;
            int x = Math.round(startX + (currentX - startX) * fraction - gridLocation[0]);
            int y = Math.round(startY + (currentY - startY) * fraction - gridLocation[1]);
            int position = mediaGrid.pointToPosition(x, y);
            if (position < 0 || position >= visibleMedia.size()) continue;

            MediaItem item = visibleMedia.get(position);
            if (!swipeVisitedUris.add(item.uri)) continue;
            if (!selectedUris.add(item.uri)) selectedUris.remove(item.uri);
            refreshSwipeSelectionTile(position, item);

        }

        lastSwipeX = currentX;
        lastSwipeY = currentY;
    }

    private void refreshSwipeSelectionTile(int position, MediaItem item) {
        int childIndex = position - mediaGrid.getFirstVisiblePosition();
        if (childIndex < 0 || childIndex >= mediaGrid.getChildCount()) return;
        View child = mediaGrid.getChildAt(childIndex);
        if (!(child instanceof MediaTile)) return;
        updateTileSelectionOutline((MediaTile) child, item);
    }

    private void updateTileSelectionOutline(MediaTile tile, MediaItem item) {
        if (!item.uri.toString().equals(tile.boundKey)) return;
        boolean selected = selectionMode && selectedUris.contains(item.uri);
        tile.setForeground(selected ? tile.selectionOutline : null);
    }

    private void refreshVisibleSelectionTiles() {
        if (mediaGrid == null || visibleMedia.isEmpty()) return;
        int firstPosition = mediaGrid.getFirstVisiblePosition();
        int childCount = mediaGrid.getChildCount();
        for (int i = 0; i < childCount; i++) {
            int position = firstPosition + i;
            if (position < 0 || position >= visibleMedia.size()) continue;
            View child = mediaGrid.getChildAt(i);
            if (child instanceof MediaTile) {
                updateTileSelectionOutline((MediaTile) child, visibleMedia.get(position));
            }
        }
    }

    private void finishSwipeSelection() {
        swipeSelectionActive = false;
        swipeDragStarted = false;
        if (mediaGrid != null) mediaGrid.removeCallbacks(edgeAutoScrollRunnable);
        swipeVisitedUris.clear();
        lastSwipeX = Float.NaN;
        lastSwipeY = Float.NaN;
        touchDownRawX = Float.NaN;
        touchDownRawY = Float.NaN;
        if (selectedUris.isEmpty()) selectionMode = false;
        updateSelectionUi();
    }

    @Override
    public boolean dispatchTouchEvent(MotionEvent event) {
        int action = event.getActionMasked();

        if (action == MotionEvent.ACTION_DOWN) {
            touchDownRawX = event.getRawX();
            touchDownRawY = event.getRawY();
            pullGestureAllowed = !selectionMode && !transferInProgress
                    && isPointInsideView(mediaGrid, event.getRawX(), event.getRawY())
                    && !isPointInsideView(controlsOverlay, event.getRawX(), event.getRawY());
            pullStartedAtTop = pullGestureAllowed && isGridAtTop();
            pullStartY = pullStartedAtTop ? event.getRawY() : Float.NaN;
            lastPullRawY = event.getRawY();
        }

        if (action == MotionEvent.ACTION_POINTER_DOWN && event.getPointerCount() >= 2) {
            if (!multiTouchActive) {
                multiTouchActive = true;
                pinchHandled = false;
                pinchStartDistance = pointerDistance(event);
                pullGestureAllowed = false;
                pullStartedAtTop = false;
                pullStartY = Float.NaN;

                if (swipeSelectionActive) {
                    swipeSelectionActive = false;
                    swipeDragStarted = false;
                    mediaGrid.removeCallbacks(edgeAutoScrollRunnable);
                    swipeVisitedUris.clear();
                    lastSwipeX = Float.NaN;
                    lastSwipeY = Float.NaN;
                    if (selectedUris.isEmpty()) selectionMode = false;
                    updateSelectionUi();
                }
            }

            // Cancel the first finger's pending long-press before the grid can fire it.
            MotionEvent cancel = MotionEvent.obtain(event);
            cancel.setAction(MotionEvent.ACTION_CANCEL);
            super.dispatchTouchEvent(cancel);
            cancel.recycle();
            return true;
        }

        if (multiTouchActive) {
            if (action == MotionEvent.ACTION_MOVE && event.getPointerCount() >= 2
                    && !pinchHandled && pinchStartDistance > 0f) {
                float distance = pointerDistance(event);
                if (distance < pinchStartDistance * 0.78f) {
                    setColumnCount(10);
                    pinchHandled = true;
                } else if (distance > pinchStartDistance * 1.22f) {
                    setColumnCount(5);
                    pinchHandled = true;
                }
            }
            if (action == MotionEvent.ACTION_UP || action == MotionEvent.ACTION_CANCEL) {
                multiTouchActive = false;
                pinchHandled = false;
                pinchStartDistance = 0f;
                touchDownRawX = Float.NaN;
                touchDownRawY = Float.NaN;
                lastPullRawY = Float.NaN;
                pullGestureAllowed = false;
            }
            return true;
        }

        if (swipeSelectionActive) {
            if (action == MotionEvent.ACTION_MOVE) {
                if (!swipeDragStarted) {
                    swipeDragStarted = true;
                    mediaGrid.removeCallbacks(edgeAutoScrollRunnable);
                    mediaGrid.postDelayed(edgeAutoScrollRunnable, 16L);
                }
                applySwipeSelectionAt(event.getRawX(), event.getRawY());
                return true;
            }
            if (action == MotionEvent.ACTION_UP || action == MotionEvent.ACTION_CANCEL) {
                finishSwipeSelection();
                return true;
            }
            return true;
        }

        if (action == MotionEvent.ACTION_MOVE && pullGestureAllowed
                && !pullStartedAtTop && !selectionMode && !transferInProgress
                && !Float.isNaN(lastPullRawY) && event.getRawY() > lastPullRawY
                && isGridAtTop()) {
            pullStartedAtTop = true;
            pullStartY = event.getRawY();
        }
        if (action == MotionEvent.ACTION_MOVE) lastPullRawY = event.getRawY();

        boolean refresh = action == MotionEvent.ACTION_UP && pullStartedAtTop
                && !Float.isNaN(pullStartY)
                && event.getRawY() - pullStartY >= dp(96)
                && isGridAtTop() && !selectionMode && !transferInProgress;

        if (action == MotionEvent.ACTION_UP || action == MotionEvent.ACTION_CANCEL) {
            pullStartY = Float.NaN;
            lastPullRawY = Float.NaN;
            pullGestureAllowed = false;
            pullStartedAtTop = false;
            touchDownRawX = Float.NaN;
            touchDownRawY = Float.NaN;
        }

        boolean handled = super.dispatchTouchEvent(event);
        if (refresh) refreshCurrentMedia();
        return handled;
    }

    private float pointerDistance(MotionEvent event) {
        return (float) Math.hypot(event.getX(0) - event.getX(1),
                event.getY(0) - event.getY(1));
    }

    private void toggleSelection(MediaItem item) {
        if (selectedUris.contains(item.uri)) selectedUris.remove(item.uri);
        else selectedUris.add(item.uri);
        if (selectedUris.isEmpty()) selectionMode = false;
        updateSelectionUi();
    }

    private void exitSelectionMode() {
        swipeSelectionActive = false;
        if (mediaGrid != null) mediaGrid.removeCallbacks(edgeAutoScrollRunnable);
        swipeVisitedUris.clear();
        lastSwipeX = Float.NaN;
        lastSwipeY = Float.NaN;
        selectionMode = false;
        selectedUris.clear();
        updateSelectionUi();
    }

    private void updateSelectionUi() {
        updateFilterCells();
        refreshVisibleSelectionTiles();
    }

    private void startMoveProgress(int total) {
        moveProgressActive = true;
        moveProgressCompleted = 0;
        moveProgressTotal = Math.max(1, total);
        lastMoveProgressDispatch = 0L;
        updateFilterCells();
    }

    private void updateMoveProgress(int completed) {
        final int current = Math.max(0, Math.min(completed, moveProgressTotal));
        long now = android.os.SystemClock.uptimeMillis();
        if (current < moveProgressTotal && current > 1
                && now - lastMoveProgressDispatch < 120L) return;
        lastMoveProgressDispatch = now;
        runOnUiThread(() -> {
            if (!moveProgressActive || filterCells[1] == null) return;
            moveProgressCompleted = current;
            filterCells[1].setText(String.valueOf(
                    Math.max(0, moveProgressTotal - current)));
        });
    }

    private void finishMoveProgress() {
        moveProgressActive = false;
        moveProgressCompleted = 0;
        moveProgressTotal = 0;
        lastMoveProgressDispatch = 0L;
        updateFilterCells();
    }

    private void deleteSelectedMedia() {
        if (internalMode) {
            deleteSelectedInternalMedia();
            return;
        }
        if (selectedUris.isEmpty()) {
            Toast.makeText(this, "请先选择媒体", Toast.LENGTH_SHORT).show(); return;
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                android.app.PendingIntent request = MediaStore.createDeleteRequest(
                        getContentResolver(), new ArrayList<>(selectedUris));
                startIntentSenderForResult(request.getIntentSender(), REQUEST_DELETE, null, 0, 0, 0);
            } catch (Exception e) {
                Toast.makeText(this, "无法发起删除授权", Toast.LENGTH_SHORT).show();
            }
        } else {
            for (Uri uri : new ArrayList<>(selectedUris)) {
                try { getContentResolver().delete(uri, null, null); }
                catch (SecurityException ignored) { }
            }
            Toast.makeText(this, "删除完成", Toast.LENGTH_SHORT).show();
            exitSelectionMode();
            loadMedia();
        }
    }

    private String defaultMediaPath(boolean video) {
        return video ? "Movies/M61207/" : "Pictures/M61207/";
    }

    private String normalizeMediaPath(String sourcePath, boolean video) {
        String fallback = defaultMediaPath(video);
        if (sourcePath == null || sourcePath.trim().isEmpty()) return fallback;
        String path = sourcePath.replace('\\', '/').trim();
        if (path.startsWith("/")) {
            String rootPath = Environment.getExternalStorageDirectory().getAbsolutePath()
                    .replace('\\', '/') + "/";
            if (path.startsWith(rootPath)) path = path.substring(rootPath.length());
            else return fallback;
        }
        while (path.startsWith("/")) path = path.substring(1);
        if (path.contains("../") || path.equals("..")) return fallback;
        if (!path.endsWith("/")) path += "/";
        return path;
    }

    private String extractOriginalName(String storedName) {
        int first = storedName.indexOf('_');
        int second = first >= 0 ? storedName.indexOf('_', first + 1) : -1;
        if (first > 0 && second > first + 1 && storedName.length() > second + 1) {
            return storedName.substring(second + 1);
        }
        return storedName;
    }

    private File metadataFile(File mediaFile) {
        return new File(mediaFile.getParentFile(), mediaFile.getName() + ".meta");
    }

    private Properties readInternalMetadata(File mediaFile) {
        Properties properties = new Properties();
        File sidecar = metadataFile(mediaFile);
        if (!sidecar.isFile()) return properties;
        try (FileInputStream input = new FileInputStream(sidecar)) {
            properties.load(input);
        } catch (Exception ignored) { }
        return properties;
    }

    private void writeInternalMetadata(File mediaFile, MediaItem source) {
        Properties properties = new Properties();
        properties.setProperty("displayName", source.displayName == null
                ? extractOriginalName(mediaFile.getName()) : source.displayName);
        properties.setProperty("relativePath", normalizeMediaPath(
                source.originalRelativePath, source.mimeType.startsWith("video/")));
        try (FileOutputStream output = new FileOutputStream(metadataFile(mediaFile))) {
            properties.store(output, "M61207 restore information");
            output.flush();
            output.getFD().sync();
        } catch (Exception ignored) {
            // The media copy remains valid; restore will use a safe default folder.
        }
    }

    private void restoreSelectedInternalMedia() {
        if (!internalMode || transferInProgress) return;
        ArrayList<MediaItem> chosen = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri) && item.internalFile != null) chosen.add(item);
        }
        if (chosen.isEmpty()) {
            Toast.makeText(this, "请先选择内部媒体", Toast.LENGTH_SHORT).show();
            return;
        }

        transferInProgress = true;
        startMoveProgress(chosen.size());

        Toast.makeText(this, "正在撤销转移，恢复到系统媒体库…", Toast.LENGTH_SHORT).show();
        mediaExecutor.execute(() -> {
            int failed = 0;
            int processed = 0;
            for (MediaItem item : chosen) {
                if (!restoreInternalItem(item)) failed++;
                updateMoveProgress(++processed);
            }

            final int failedCount = failed;
            runOnUiThread(() -> {
                transferInProgress = false;
                finishMoveProgress();
                internalMode = false;
                archiveMode = false;
                selectionMode = false;
                selectedUris.clear();
                activeFilters.clear();

                updateSelectionUi();
                loadMedia();
                Toast.makeText(this, failedCount == 0
                        ? "已恢复到外部界面" : "部分恢复失败，副本仍保留在内部空间",
                        Toast.LENGTH_LONG).show();
            });
        });
    }

    private boolean restoreInternalItem(MediaItem item) {
        File source = item.internalFile;
        if (source == null || !source.isFile() || source.length() <= 0) return false;
        String name = item.displayName == null || item.displayName.trim().isEmpty()
                ? extractOriginalName(source.getName()) : item.displayName;
        String relativePath = normalizeMediaPath(item.originalRelativePath,
                item.mimeType.startsWith("video/"));

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            ContentResolver resolver = getContentResolver();
            Uri collection = item.mimeType.startsWith("video/")
                    ? MediaStore.Video.Media.EXTERNAL_CONTENT_URI
                    : MediaStore.Images.Media.EXTERNAL_CONTENT_URI;
            ContentValues values = new ContentValues();
            values.put(MediaStore.MediaColumns.DISPLAY_NAME, name);
            values.put(MediaStore.MediaColumns.MIME_TYPE, item.mimeType);
            values.put(MediaStore.MediaColumns.RELATIVE_PATH, relativePath);
            values.put(MediaStore.MediaColumns.IS_PENDING, 1);
            Uri restoredUri = null;
            try {
                restoredUri = resolver.insert(collection, values);
                if (restoredUri == null) return false;
                long copied = 0L;
                try (InputStream input = new FileInputStream(source);
                     OutputStream output = resolver.openOutputStream(restoredUri, "w")) {
                    if (output == null) throw new IOException("Media destination unavailable");
                    byte[] buffer = new byte[64 * 1024];
                    int read;
                    while ((read = input.read(buffer)) != -1) {
                        output.write(buffer, 0, read);
                        copied += read;
                    }
                    output.flush();
                }
                if (copied != source.length()) throw new IOException("Incomplete restore copy");
                ContentValues publish = new ContentValues();
                publish.put(MediaStore.MediaColumns.IS_PENDING, 0);
                if (resolver.update(restoredUri, publish, null, null) <= 0) {
                    throw new IOException("Unable to publish restored media");
                }
                source.delete();
                File sidecar = metadataFile(source);
                if (sidecar.exists()) sidecar.delete();
                return true;
            } catch (Exception ignored) {
                if (restoredUri != null) {
                    try { resolver.delete(restoredUri, null, null); } catch (Exception ignoredAgain) { }
                }
                return false;
            }
        }

        File publicDirectory = new File(Environment.getExternalStorageDirectory(), relativePath);
        if (!publicDirectory.exists() && !publicDirectory.mkdirs()) return false;
        File destination = new File(publicDirectory, name);
        if (destination.exists()) {
            String base = name;
            String ext = "";
            int dot = name.lastIndexOf('.');
            if (dot > 0) {
                base = name.substring(0, dot);
                ext = name.substring(dot);
            }
            int suffix = 1;
            do {
                destination = new File(publicDirectory, base + " (" + suffix++ + ")" + ext);
            } while (destination.exists());
        }
        try (InputStream input = new FileInputStream(source);
             OutputStream output = new FileOutputStream(destination)) {
            byte[] buffer = new byte[64 * 1024];
            int read;
            long copied = 0L;
            while ((read = input.read(buffer)) != -1) {
                output.write(buffer, 0, read);
                copied += read;
            }
            output.flush();
            if (copied != source.length()) throw new IOException("Incomplete restore copy");
            MediaScannerConnection.scanFile(this, new String[]{destination.getAbsolutePath()},
                    new String[]{item.mimeType}, null);
            source.delete();
            File sidecar = metadataFile(source);
            if (sidecar.exists()) sidecar.delete();
            return true;
        } catch (Exception ignored) {
            if (destination.exists()) destination.delete();
            return false;
        }
    }

    private void deleteSelectedInternalMedia() {
        ArrayList<File> files = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri) && item.internalFile != null) files.add(item.internalFile);
        }
        if (files.isEmpty()) {
            Toast.makeText(this, "请先选择媒体", Toast.LENGTH_SHORT).show();
            return;
        }
        mediaExecutor.execute(() -> {
            for (File file : files) deleteLocalMediaFile(file);
            runOnUiThread(() -> {
                Toast.makeText(this, "删除完成", Toast.LENGTH_SHORT).show();
                exitSelectionMode();
                if (archiveMode) loadArchiveMedia();
                else loadInternalMedia();
            });
        });
    }

    private boolean deleteLocalMediaFile(File mediaFile) {
        if (mediaFile == null) return false;
        boolean deleted = !mediaFile.exists() || mediaFile.delete();
        File sidecar = metadataFile(mediaFile);
        if (sidecar.exists()) sidecar.delete();
        return deleted;
    }

    private void deleteLocalMediaFiles(List<File> files) {
        if (files != null) for (File file : files) deleteLocalMediaFile(file);
    }

    private File uniqueFile(File directory, String requestedName) {
        File destination = new File(directory, requestedName);
        if (!destination.exists()) return destination;
        String base = requestedName;
        String extension = "";
        int dot = requestedName.lastIndexOf('.');
        if (dot > 0) {
            base = requestedName.substring(0, dot);
            extension = requestedName.substring(dot);
        }
        int suffix = 1;
        do {
            destination = new File(directory, base + " (" + suffix++ + ")" + extension);
        } while (destination.exists());
        return destination;
    }

    private boolean copyFile(File source, File destination) {
        try (InputStream input = new FileInputStream(source);
             OutputStream output = new FileOutputStream(destination)) {
            byte[] buffer = new byte[32 * 1024];
            int read;
            long copied = 0L;
            while ((read = input.read(buffer)) != -1) {
                output.write(buffer, 0, read);
                copied += read;
            }
            output.flush();
            return copied == source.length();
        } catch (Exception ignored) {
            if (destination.exists()) destination.delete();
            return false;
        }
    }

    private boolean moveLocalMediaFile(File source, File destinationDirectory) {
        if (source == null || !source.isFile()) return false;
        if (!destinationDirectory.exists() && !destinationDirectory.mkdirs()) return false;
        File destination = uniqueFile(destinationDirectory, source.getName());
        if (!source.renameTo(destination)) return false;
        File sourceSidecar = metadataFile(source);
        if (sourceSidecar.exists()) {
            File destinationSidecar = metadataFile(destination);
            if (!sourceSidecar.renameTo(destinationSidecar)) {
                if (!copyFile(sourceSidecar, destinationSidecar)) {
                    destination.renameTo(source);
                    return false;
                }
                sourceSidecar.delete();
            }
        }
        return true;
    }

    private File copyMediaToDirectory(MediaItem item, File directory) {
        if (!directory.exists() && !directory.mkdirs()) return null;
        String safeName = item.displayName == null ? "media" : item.displayName;
        safeName = safeName.replace('/', '_').replace((char) 92, '_').trim();
        if (safeName.isEmpty()) safeName = "media";
        File destination = uniqueFile(directory, System.currentTimeMillis() + "_"
                + UUID.randomUUID().toString().substring(0, 8) + "_" + safeName);
        try (InputStream input = getContentResolver().openInputStream(item.uri);
             FileOutputStream output = new FileOutputStream(destination)) {
            if (input == null) throw new IOException("Media input unavailable");
            byte[] buffer = new byte[64 * 1024];
            int read;
            long copied = 0L;
            while ((read = input.read(buffer)) != -1) {
                output.write(buffer, 0, read);
                copied += read;
            }
            output.flush();
            output.getFD().sync();
            if (copied <= 0 || (item.size > 0 && copied != item.size)) {
                throw new IOException("Incomplete media copy");
            }
            writeInternalMetadata(destination, item);
            return destination;
        } catch (Exception ignored) {
            deleteLocalMediaFile(destination);
            return null;
        }
    }

    private void moveSelectedInternalArchive() {
        if (!internalMode || transferInProgress) return;
        ArrayList<MediaItem> chosen = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri) && item.internalFile != null) chosen.add(item);
        }
        if (chosen.isEmpty()) return;

        boolean movingIntoArchive = !archiveMode;
        File destination = new File(getFilesDir(),
                movingIntoArchive ? "internal_archive" : "private_media");
        transferInProgress = true;
        startMoveProgress(chosen.size());
        mediaExecutor.execute(() -> {
            boolean moved = false;
            boolean failed = false;
            int processed = 0;
            for (MediaItem item : chosen) {
                if (moveLocalMediaFile(item.internalFile, destination)) moved = true;
                else failed = true;
                updateMoveProgress(++processed);
            }
            final boolean anyMoved = moved;
            final boolean anyFailed = failed;
            runOnUiThread(() -> {
                transferInProgress = false;
                finishMoveProgress();
                selectionMode = false;
                selectedUris.clear();
                updateSelectionUi();
                refreshCurrentMedia();
                Toast.makeText(this, !anyMoved ? "移动失败，媒体仍保留"
                        : anyFailed ? "部分媒体移动失败" : "移动完成", Toast.LENGTH_SHORT).show();
            });
        });
    }

    private void transferSelectedMediaToInternal(boolean toArchive) {
        if (internalMode || transferInProgress || selectedUris.isEmpty()) return;
        ArrayList<MediaItem> chosen = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri)) chosen.add(item);
        }
        if (chosen.isEmpty()) return;

        transferInProgress = true;
        startMoveProgress(chosen.size());

        mediaExecutor.execute(() -> {
            ArrayList<Uri> copiedSources = new ArrayList<>();
            ArrayList<File> importedFiles = new ArrayList<>();
            int failed = 0;
            File directory = new File(getFilesDir(),
                    toArchive ? "internal_archive" : "private_media");
            if (!directory.exists() && !directory.mkdirs()) {
                failed = chosen.size();
                updateMoveProgress(chosen.size());
            } else {
                int processed = 0;
                for (MediaItem item : chosen) {
                    File copy = copyMediaToDirectory(item, directory);
                    if (copy == null) failed++;
                    else {
                        importedFiles.add(copy);
                        copiedSources.add(item.uri);
                    }
                    updateMoveProgress(++processed);
                }
            }
            final int failureCount = failed;
            runOnUiThread(() -> finishTransferToInternal(
                    copiedSources, importedFiles, failureCount, toArchive));
        });
    }

    private void finishTransferToInternal(ArrayList<Uri> copiedSources,
                                          ArrayList<File> importedFiles, int failedCount,
                                          boolean toArchive) {
        transferInProgress = false;
        finishMoveProgress();

        if (copiedSources.isEmpty()) {
            Toast.makeText(this, "转移失败，原媒体未删除", Toast.LENGTH_LONG).show();
            updateSelectionUi();
            return;
        }
        selectionMode = false;
        selectedUris.clear();
        updateSelectionUi();
        startInternalThumbnailPrefetch(importedFiles);
        refreshCurrentMedia();
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                android.app.PendingIntent request = MediaStore.createDeleteRequest(
                        getContentResolver(), copiedSources);
                startIntentSenderForResult(request.getIntentSender(), REQUEST_TRANSFER_DELETE,
                        null, 0, 0, 0);
                Toast.makeText(this, failedCount == 0
                        ? "已复制，请确认移除外部原件" : "部分媒体已复制，请确认移除外部原件",
                        Toast.LENGTH_LONG).show();
            } catch (Exception ignored) {
                Toast.makeText(this, "已复制到内部空间，外部原件保留", Toast.LENGTH_LONG).show();
            }
        } else {
            for (Uri uri : copiedSources) {
                try {
                    getContentResolver().delete(uri, null, null);
                } catch (SecurityException ignored) { }
            }
            Toast.makeText(this, failedCount == 0
                    ? "已转移到内部空间" : "部分媒体已转移，失败项仍保留",
                    Toast.LENGTH_LONG).show();
        }
    }

    @Override
    protected void onActivityResult(int requestCode, int resultCode, Intent data) {
        super.onActivityResult(requestCode, resultCode, data);
        if (requestCode == REQUEST_DELETE) {
            if (resultCode == RESULT_OK) {
                Toast.makeText(this, "删除完成", Toast.LENGTH_SHORT).show();
                exitSelectionMode();
                loadMedia();
            } else {
                Toast.makeText(this, "已取消删除", Toast.LENGTH_SHORT).show();
            }
        } else if (requestCode == REQUEST_TRANSFER_DELETE) {
            if (resultCode == RESULT_OK) {
                Toast.makeText(this, "外部原件已移除", Toast.LENGTH_LONG).show();
            } else {
                Toast.makeText(this, "内部副本已保存，外部原件保留", Toast.LENGTH_LONG).show();
            }
            refreshCurrentMedia();
        }
    }

    private void requestMissingPermissionsOrLoad() {
        ArrayList<String> requested = new ArrayList<>();

        if (Build.VERSION.SDK_INT >= 33) {
            if (!canReadImages()) requested.add(Manifest.permission.READ_MEDIA_IMAGES);
            if (!canReadVideos()) requested.add(Manifest.permission.READ_MEDIA_VIDEO);
            if (Build.VERSION.SDK_INT >= 34
                    && checkSelfPermission(Manifest.permission.READ_MEDIA_VISUAL_USER_SELECTED)
                    != PackageManager.PERMISSION_GRANTED) {
                requested.add(Manifest.permission.READ_MEDIA_VISUAL_USER_SELECTED);
            }
        } else {
            if (checkSelfPermission(Manifest.permission.READ_EXTERNAL_STORAGE)
                    != PackageManager.PERMISSION_GRANTED) {
                requested.add(Manifest.permission.READ_EXTERNAL_STORAGE);
            }
            if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q
                    && checkSelfPermission(Manifest.permission.WRITE_EXTERNAL_STORAGE)
                    != PackageManager.PERMISSION_GRANTED) {
                requested.add(Manifest.permission.WRITE_EXTERNAL_STORAGE);
            }
        }

        if (!requested.isEmpty()) {
            requestPermissions(requested.toArray(new String[0]), REQUEST_MEDIA);
        } else {
            loadMedia();
        }
    }

    private boolean canReadImages() {
        if (Build.VERSION.SDK_INT >= 33) {
            if (checkSelfPermission(Manifest.permission.READ_MEDIA_IMAGES)
                    == PackageManager.PERMISSION_GRANTED) return true;
            return Build.VERSION.SDK_INT >= 34
                    && checkSelfPermission(Manifest.permission.READ_MEDIA_VISUAL_USER_SELECTED)
                    == PackageManager.PERMISSION_GRANTED;
        }
        return checkSelfPermission(Manifest.permission.READ_EXTERNAL_STORAGE)
                == PackageManager.PERMISSION_GRANTED;
    }

    private boolean canReadVideos() {
        if (Build.VERSION.SDK_INT >= 33) {
            if (checkSelfPermission(Manifest.permission.READ_MEDIA_VIDEO)
                    == PackageManager.PERMISSION_GRANTED) return true;
            return Build.VERSION.SDK_INT >= 34
                    && checkSelfPermission(Manifest.permission.READ_MEDIA_VISUAL_USER_SELECTED)
                    == PackageManager.PERMISSION_GRANTED;
        }
        return checkSelfPermission(Manifest.permission.READ_EXTERNAL_STORAGE)
                == PackageManager.PERMISSION_GRANTED;
    }

    @Override
    public void onRequestPermissionsResult(int requestCode, String[] permissions,
                                           int[] grantResults) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults);
        if (requestCode == REQUEST_MEDIA) {
            loadMedia();
        }
    }

    private void loadMedia() {
        final boolean readImages = canReadImages();
        final boolean readVideos = canReadVideos();

        mediaExecutor.execute(() -> {
            ArrayList<MediaItem> loaded = new ArrayList<>();
            if (readImages) queryImages(loaded);
            if (readVideos) queryVideos(loaded);

            runOnUiThread(() -> {
                if (internalMode || archiveMode) return;
                allMedia.clear();
                allMedia.addAll(loaded);
                applyFiltersAndSort();
            });
        });
    }

    private void queryImages(List<MediaItem> output) {
        queryCollection(MediaStore.Images.Media.EXTERNAL_CONTENT_URI,
                MediaStore.Images.Media._ID, false, output);
    }

    private void queryVideos(List<MediaItem> output) {
        queryCollection(MediaStore.Video.Media.EXTERNAL_CONTENT_URI,
                MediaStore.Video.Media._ID, true, output);
    }

    private void queryCollection(Uri collection, String idColumn, boolean isVideo,
                                 List<MediaItem> output) {
        ArrayList<String> projection = new ArrayList<>();
        projection.add(idColumn);
        projection.add(MediaStore.MediaColumns.DISPLAY_NAME);
        projection.add(MediaStore.MediaColumns.MIME_TYPE);
        projection.add(MediaStore.MediaColumns.DATE_ADDED);
        projection.add(MediaStore.MediaColumns.SIZE);
        String pathColumn = Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q
                ? MediaStore.MediaColumns.RELATIVE_PATH : MediaStore.MediaColumns.DATA;
        projection.add(pathColumn);

        Cursor cursor = null;
        try {
            ContentResolver resolver = getContentResolver();
            cursor = resolver.query(collection, projection.toArray(new String[0]),
                    null, null, null);
            if (cursor == null) return;

            int idIndex = cursor.getColumnIndex(idColumn);
            int nameIndex = cursor.getColumnIndex(MediaStore.MediaColumns.DISPLAY_NAME);
            int mimeIndex = cursor.getColumnIndex(MediaStore.MediaColumns.MIME_TYPE);
            int dateIndex = cursor.getColumnIndex(MediaStore.MediaColumns.DATE_ADDED);
            int sizeIndex = cursor.getColumnIndex(MediaStore.MediaColumns.SIZE);
            int pathIndex = cursor.getColumnIndex(pathColumn);

            while (cursor.moveToNext()) {
                long id = idIndex >= 0 ? cursor.getLong(idIndex) : -1L;
                if (id < 0) continue;

                String name = nameIndex >= 0 ? safeString(cursor, nameIndex) : "";
                String path = pathIndex >= 0 ? safeString(cursor, pathIndex) : "";
                String mime = mimeIndex >= 0 ? safeString(cursor, mimeIndex) : "";
                if (mime.isEmpty()) mime = isVideo ? "video/*" : "image/*";
                long date = dateIndex >= 0 ? cursor.getLong(dateIndex) : 0L;
                long size = sizeIndex >= 0 ? cursor.getLong(sizeIndex) : 0L;

                String combined = (name + " " + path).toLowerCase(Locale.ROOT);
                int flags;
                if (isVideo) {
                    flags = isScreenRecording(combined) ? FLAG_RECORDING : FLAG_VIDEO;
                } else {
                    flags = isScreenshot(combined) ? FLAG_SCREENSHOT : FLAG_PHOTO;
                }

                Uri itemUri = ContentUris.withAppendedId(collection, id);
                String originalRelativePath = normalizeMediaPath(path, isVideo);
                output.add(new MediaItem(itemUri, mime, name, id, date, size, flags,
                        null, name, originalRelativePath));
            }
        } catch (SecurityException ignored) {
            // Media permissions can change while the query is running.
        } finally {
            if (cursor != null) cursor.close();
        }
    }

    private String safeString(Cursor cursor, int index) {
        String value = cursor.getString(index);
        return value == null ? "" : value;
    }

    private boolean isScreenshot(String value) {
        return value.contains("screenshot")
                || value.contains("screen_shot")
                || value.contains("screen-shot")
                || value.contains("screenshots")
                || value.contains("截屏")
                || value.contains("截图")
                || value.contains("屏幕截图");
    }

    private boolean isScreenRecording(String value) {
        return value.startsWith("record")
                || value.contains("record_")
                || value.contains("screenrecord")
                || value.contains("screen_record")
                || value.contains("screen record")
                || value.contains("screencast")
                || value.contains("录屏")
                || value.contains("录制屏幕");
    }

    private void applyFiltersAndSort() {
        visibleMedia.clear();

        int selectedMask = 0;
        for (Filter filter : activeFilters) selectedMask |= filter.flag;

        for (MediaItem item : allMedia) {
            boolean matches;
            if (selectedMask == 0) {
                matches = true;
            } else {
                matches = (item.flags & selectedMask) != 0;
            }
            if (matches) visibleMedia.add(item);
        }

        Comparator<MediaItem> comparator;
        if (sortBySize) {
            comparator = (a, b) -> Long.compare(b.size, a.size);
        } else {
            comparator = (a, b) -> Long.compare(b.dateAdded, a.dateAdded);
        }
        Collections.sort(visibleMedia, comparator);
        updateFilterCells();
        if (mediaAdapter != null) mediaAdapter.notifyDataSetChanged();
    }

    private void openMedia(MediaItem item) {
        String mimeType = null;
        try {
            mimeType = getContentResolver().getType(item.uri);
        } catch (Exception ignored) {
            // Fall back to the MIME type captured when the media list was loaded.
        }
        if (mimeType == null || mimeType.trim().isEmpty()) {
            mimeType = item.mimeType;
        }
        if (mimeType == null || mimeType.trim().isEmpty()
                || "*/*".equals(mimeType)) {
            mimeType = (item.flags & (FLAG_VIDEO | FLAG_RECORDING)) != 0
                    ? "video/*" : "image/*";
        }

        Intent intent = new Intent(Intent.ACTION_VIEW);
        intent.setDataAndType(item.uri, mimeType);
        intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
        intent.setClipData(ClipData.newRawUri(item.displayName, item.uri));
        try {
            startActivity(intent);
        } catch (Exception ignored) {
            Intent chooser = Intent.createChooser(intent, null);
            chooser.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
            chooser.setClipData(ClipData.newRawUri(item.displayName, item.uri));
            try {
                startActivity(chooser);
            } catch (Exception ignoredAgain) {
                // No compatible viewer is installed for this media type.
            }
        }
    }

    private int dp(int value) {
        return Math.round(value * getResources().getDisplayMetrics().density);
    }

    private final class MediaTile extends FrameLayout {
        final ImageView thumbnail;
        final TextView fileSize;
        final GradientDrawable selectionOutline;
        String boundKey;
        Bitmap displayedThumbnail;

        MediaTile() {
            super(MainActivity.this);
            setBackgroundColor(BLACK);
            setClipToPadding(true);
            selectionOutline = new GradientDrawable();
            selectionOutline.setColor(Color.TRANSPARENT);
            selectionOutline.setStroke(Math.max(1, dp(1)), WHITE);

            thumbnail = new ImageView(MainActivity.this);
            thumbnail.setScaleType(ImageView.ScaleType.CENTER_CROP);
            thumbnail.setBackgroundColor(BLACK);
            addView(thumbnail, new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT,
                    ViewGroup.LayoutParams.MATCH_PARENT));

            fileSize = new TextView(MainActivity.this);
            fileSize.setTextColor(Color.WHITE);
            fileSize.setTextSize(11);
            fileSize.setTypeface(android.graphics.Typeface.DEFAULT, android.graphics.Typeface.BOLD);
            fileSize.setGravity(Gravity.CENTER);
            fileSize.setIncludeFontPadding(false);
            fileSize.setSingleLine(false);
            fileSize.setMaxLines(2);
            fileSize.setLineSpacing(0f, 0.9f);
            fileSize.setBackgroundColor(Color.TRANSPARENT);
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                fileSize.setAutoSizeTextTypeUniformWithConfiguration(6, 11, 1,
                        android.util.TypedValue.COMPLEX_UNIT_SP);
            }
            FrameLayout.LayoutParams labelParams = new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT,
                    ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.CENTER);
            labelParams.leftMargin = dp(1);
            labelParams.rightMargin = dp(1);
            addView(fileSize, labelParams);

            setLayoutParams(new AbsListView.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
        }

        @Override
        protected void onMeasure(int widthMeasureSpec, int heightMeasureSpec) {
            int width = MeasureSpec.getSize(widthMeasureSpec);
            int height = Math.round(width * 16f / 9f);
            setMeasuredDimension(width, height);
            int childWidth = MeasureSpec.makeMeasureSpec(width, MeasureSpec.EXACTLY);
            int childHeight = MeasureSpec.makeMeasureSpec(height, MeasureSpec.EXACTLY);
            thumbnail.measure(childWidth, childHeight);
            fileSize.measure(
                    MeasureSpec.makeMeasureSpec(Math.max(0, width - dp(2)), MeasureSpec.EXACTLY),
                    MeasureSpec.makeMeasureSpec(height, MeasureSpec.AT_MOST));
        }

        @Override
        protected void onLayout(boolean changed, int left, int top, int right, int bottom) {
            int width = right - left;
            int height = bottom - top;
            thumbnail.layout(0, 0, width, height);
            int labelWidth = fileSize.getMeasuredWidth();
            int labelHeight = fileSize.getMeasuredHeight();
            int labelLeft = (width - labelWidth) / 2;
            int labelTop = (height - labelHeight) / 2;
            fileSize.layout(labelLeft, labelTop, labelLeft + labelWidth, labelTop + labelHeight);
        }
    }

    private String formatVideoFileSize(long bytes) {
        if (bytes < 0) return "--";
        if (bytes < 1024L) return bytes + "\nB";
        final String[] units = {"KB", "MB", "GB", "TB"};
        double value = bytes;
        int unit = -1;
        do {
            value /= 1024.0;
            unit++;
        } while (value >= 1024.0 && unit < units.length - 1);
        return String.format(Locale.ROOT, "%.1f\n%s", value, units[unit]);
    }

    private final class MediaAdapter extends BaseAdapter {
        @Override
        public int getCount() {
            return visibleMedia.size();
        }

        @Override
        public MediaItem getItem(int position) {
            return visibleMedia.get(position);
        }

        @Override
        public long getItemId(int position) {
            return getItem(position).id;
        }

        @Override
        public View getView(int position, View convertView, ViewGroup parent) {
            MediaTile tile = convertView instanceof MediaTile
                    ? (MediaTile) convertView : new MediaTile();

            MediaItem item = getItem(position);
            String key = item.uri.toString();
            boolean sameItem = key.equals(tile.boundKey);
            tile.boundKey = key;
            tile.setTag(key);
            tile.thumbnail.setImageAlpha(255);
            tile.setBackgroundColor(BLACK);
            tile.setForeground(selectionMode && selectedUris.contains(item.uri)
                    ? tile.selectionOutline : null);
            if (!sameItem) {
                tile.thumbnail.setImageDrawable(null);
                tile.displayedThumbnail = null;
            }

            boolean isVideo = item.mimeType != null && item.mimeType.startsWith("video/");
            tile.fileSize.setVisibility(isVideo ? View.VISIBLE : View.GONE);
            if (isVideo) {
                tile.fileSize.setTextSize(columnCount >= 10 ? 9f : 11f);
                tile.fileSize.setText(formatVideoFileSize(item.size));
            }

            // Use the five-column thumbnail size as the single canonical size.
            // Ten-column tiles display this bitmap scaled down, avoiding a second
            // decode and a second on-disk thumbnail variant for the same media.
            int width = Math.max(1, getResources().getDisplayMetrics().widthPixels / 5);
            int height = Math.max(1, Math.round(width * 16f / 9f));
            Bitmap cachedThumbnail = thumbnailCache.get(key);
            if (cachedThumbnail != null) {
                if (tile.displayedThumbnail != cachedThumbnail) {
                    tile.thumbnail.setImageBitmap(cachedThumbnail);
                    tile.displayedThumbnail = cachedThumbnail;
                }
            } else if (item.internalFile == null || internalThumbnailPrefetchScanComplete) {
                requestThumbnail(item, key, width, height, thumbnailExecutor);
            }
            return tile;
        }
    }

    private void requestThumbnail(MediaItem item, String key, int width, int height,
                                   ExecutorService executor) {
        if (thumbnailCache.get(key) != null || !thumbnailRequests.add(key)) return;
        executor.execute(() -> {
            try {
                Bitmap bitmap = loadThumbnail(item, width, height);
                if (bitmap != null) {
                    thumbnailCache.put(key, bitmap);
                    runOnUiThread(() -> refreshVisibleThumbnailTiles(key, bitmap));
                }
            } finally {
                thumbnailRequests.remove(key);
            }
        });
    }

    private void refreshVisibleThumbnailTiles(String key, Bitmap bitmap) {
        if (mediaGrid == null) return;
        int childCount = mediaGrid.getChildCount();
        for (int i = 0; i < childCount; i++) {
            View child = mediaGrid.getChildAt(i);
            if (child instanceof MediaTile) {
                MediaTile tile = (MediaTile) child;
                if (key.equals(tile.boundKey) && tile.displayedThumbnail != bitmap) {
                    tile.thumbnail.setImageBitmap(bitmap);
                    tile.displayedThumbnail = bitmap;
                }
            }
        }
    }

    private Bitmap loadThumbnail(MediaItem item, int width, int height) {
        boolean isVideo = item.mimeType != null && item.mimeType.startsWith("video/");

        // Private files are already directly accessible: avoid routing them through
        // FileProvider/ContentResolver's typed-thumbnail path, which adds overhead.
        if (item.internalFile != null) {
            File diskCache = getInternalThumbnailCacheFile(item, width, height);
            if (diskCache.isFile() && diskCache.length() > 0L) {
                Bitmap cached = BitmapFactory.decodeFile(diskCache.getAbsolutePath());
                if (cached != null) return cached;
                // A partial cache write must never block regeneration.
                diskCache.delete();
            }
            Bitmap decoded = isVideo
                    ? decodeInternalVideoThumbnail(item.internalFile, width, height)
                    : decodeInternalImageThumbnail(item.internalFile, width, height);
            if (decoded != null) saveInternalThumbnailCache(diskCache, decoded);
            return decoded;
        }

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            try {
                return getContentResolver().loadThumbnail(item.uri,
                        new Size(width, height), null);
            } catch (Exception ignored) {
                // Fall through to the MediaStore-compatible decoder.
            }
        } else {
            try {
                Bitmap thumbnail = isVideo
                        ? MediaStore.Video.Thumbnails.getThumbnail(getContentResolver(),
                                item.id, MediaStore.Video.Thumbnails.MINI_KIND, null)
                        : MediaStore.Images.Thumbnails.getThumbnail(getContentResolver(),
                                item.id, MediaStore.Images.Thumbnails.MINI_KIND, null);
                if (thumbnail != null) return thumbnail;
            } catch (Exception ignored) {
                // Fall through to the shared decoder.
            }
        }

        if (isVideo) {
            MediaMetadataRetriever retriever = new MediaMetadataRetriever();
            try {
                retriever.setDataSource(this, item.uri);
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O_MR1) {
                    return retriever.getScaledFrameAtTime(0L,
                            MediaMetadataRetriever.OPTION_CLOSEST_SYNC, width, height);
                }
                return retriever.getFrameAtTime(0L,
                        MediaMetadataRetriever.OPTION_CLOSEST_SYNC);
            } catch (Exception ignored) {
                return null;
            } finally {
                try { retriever.release(); } catch (Exception ignored) { }
            }
        }

        return decodeFallback(item, width, height);
    }

    private File getInternalThumbnailCacheFile(MediaItem item, int width, int height) {
        File directory = new File(getCacheDir(), "internal_thumbnails");
        if (!directory.isDirectory()) directory.mkdirs();
        File source = item.internalFile;
        // Stored filenames are unique and remain unchanged when media moves between
        // private_media and internal_archive, so the disk thumbnail survives that move.
        String identity = source.getName() + "|" + source.length() + "|"
                + source.lastModified() + "|" + width + "x" + height;
        try {
            byte[] digest = MessageDigest.getInstance("SHA-256")
                    .digest(identity.getBytes(java.nio.charset.StandardCharsets.UTF_8));
            StringBuilder name = new StringBuilder(digest.length * 2);
            for (byte value : digest) name.append(String.format(Locale.ROOT, "%02x", value & 0xff));
            return new File(directory, name + ".jpg");
        } catch (NoSuchAlgorithmException impossible) {
            throw new IllegalStateException(impossible);
        }
    }

    private void saveInternalThumbnailCache(File target, Bitmap bitmap) {
        File temporary = new File(target.getParentFile(), target.getName() + ".tmp");
        try (FileOutputStream stream = new FileOutputStream(temporary)) {
            if (bitmap.compress(Bitmap.CompressFormat.JPEG, 88, stream)) {
                stream.flush();
                if (!temporary.renameTo(target)) {
                    temporary.delete();
                }
            } else {
                temporary.delete();
            }
        } catch (IOException ignored) {
            temporary.delete();
        }
        trimInternalThumbnailCache(target.getParentFile());
    }

    private synchronized void trimInternalThumbnailCache(File directory) {
        long now = android.os.SystemClock.uptimeMillis();
        if (now - lastInternalThumbnailCacheTrim < 60000L) return;
        lastInternalThumbnailCacheTrim = now;
        File[] files = directory.listFiles();
        if (files == null) return;
        long total = 0L;
        for (File file : files) if (file.isFile()) total += file.length();
        final long limit = 2048L * 1024L * 1024L;
        if (total <= limit) return;
        java.util.Arrays.sort(files, (a, b) -> Long.compare(a.lastModified(), b.lastModified()));
        for (File file : files) {
            if (!file.isFile()) continue;
            long length = file.length();
            if (file.delete()) total -= length;
            if (total <= limit * 3L / 4L) break;
        }
    }

    private Bitmap decodeInternalVideoThumbnail(File file, int width, int height) {
        MediaMetadataRetriever retriever = new MediaMetadataRetriever();
        try {
            retriever.setDataSource(file.getAbsolutePath());
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O_MR1) {
                Bitmap frame = retriever.getScaledFrameAtTime(0L,
                        MediaMetadataRetriever.OPTION_CLOSEST_SYNC, width, height);
                if (frame != null) return frame;
            }
            Bitmap frame = retriever.getFrameAtTime(0L,
                    MediaMetadataRetriever.OPTION_CLOSEST_SYNC);
            if (frame != null) return frame;
            return retriever.getFrameAtTime(-1L,
                    MediaMetadataRetriever.OPTION_CLOSEST_SYNC);
        } catch (Exception ignored) {
            return null;
        } finally {
            try { retriever.release(); } catch (Exception ignored) { }
        }
    }

    private Bitmap decodeInternalImageThumbnail(File file, int width, int height) {
        BitmapFactory.Options bounds = new BitmapFactory.Options();
        bounds.inJustDecodeBounds = true;
        BitmapFactory.decodeFile(file.getAbsolutePath(), bounds);
        if (bounds.outWidth <= 0 || bounds.outHeight <= 0) return null;

        int sample = 1;
        while (bounds.outWidth / sample > width * 2
                || bounds.outHeight / sample > height * 2) {
            sample *= 2;
        }
        BitmapFactory.Options options = new BitmapFactory.Options();
        options.inSampleSize = sample;
        return BitmapFactory.decodeFile(file.getAbsolutePath(), options);
    }

    private Bitmap decodeFallback(MediaItem item, int width, int height) {
        try (InputStream stream = getContentResolver().openInputStream(item.uri)) {
            if (stream == null) return null;
            BitmapFactory.Options bounds = new BitmapFactory.Options();
            bounds.inJustDecodeBounds = true;
            BitmapFactory.decodeStream(stream, null, bounds);
            if (bounds.outWidth <= 0 || bounds.outHeight <= 0) return null;
            int sample = 1;
            while (bounds.outWidth / sample > width * 2
                    || bounds.outHeight / sample > height * 2) {
                sample *= 2;
            }
            try (InputStream decoded = getContentResolver().openInputStream(item.uri)) {
                if (decoded == null) return null;
                BitmapFactory.Options options = new BitmapFactory.Options();
                options.inSampleSize = sample;
                return BitmapFactory.decodeStream(decoded, null, options);
            }
        } catch (Exception ignored) {
            return null;
        }
    }

    @Override
    public void onBackPressed() {
        if (selectionMode) {
            exitSelectionMode();
            return;
        }
        super.onBackPressed();
    }

    @Override
    protected void onDestroy() {
        if (mediaGrid != null) mediaGrid.removeCallbacks(edgeAutoScrollRunnable);
        swipeSelectionActive = false;
        mediaExecutor.shutdownNow();
        thumbnailExecutor.shutdownNow();
        thumbnailCache.evictAll();
        super.onDestroy();
    }
}
