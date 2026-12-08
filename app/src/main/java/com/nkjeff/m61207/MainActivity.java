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
import java.util.HashSet;
import java.util.Set;
import java.util.Properties;
import java.util.UUID;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.ThreadPoolExecutor;
import java.util.concurrent.TimeUnit;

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
    private static final int REQUEST_EXTERNAL_ARCHIVE_MOVE = 61210;
    private static final int REQUEST_DELETE_EXTERNAL_ARCHIVE = 61211;

    private enum Filter {
        PHOTO("图", FLAG_PHOTO),
        SCREENSHOT("截", FLAG_SCREENSHOT),
        VIDEO("视", FLAG_VIDEO),
        RECORDING("录", FLAG_RECORDING);

        final String label;
        final int flag;

        Filter(String label, int flag) {
            this.label = label;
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
    // Thumbnail work is isolated from MediaStore scans and kept in a bounded queue.
    // This prevents fast scrolling through large libraries from building an unbounded backlog.
    private final ThreadPoolExecutor thumbnailExecutor = new ThreadPoolExecutor(
            2, 2, 0L, TimeUnit.MILLISECONDS, new ArrayBlockingQueue<>(48),
            new ThreadPoolExecutor.DiscardOldestPolicy());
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
    private LinearLayout topRow;
    private LinearLayout bottomRow;
    private GridView mediaGrid;
    private MediaAdapter mediaAdapter;
    private final TextView[] filterCells = new TextView[4];
    private final TextView[] bottomCells = new TextView[4];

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
    private final ArrayList<MediaItem> pendingExternalArchiveItems = new ArrayList<>();
    private final ArrayList<Uri> pendingExternalArchiveDeleteUris = new ArrayList<>();
    private boolean pendingExternalArchiveToArchive = false;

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
        controls.setOrientation(LinearLayout.VERTICAL);
        controls.setGravity(Gravity.CENTER);
        controls.setBackgroundColor(Color.TRANSPARENT);

        topRow = new LinearLayout(this);
        topRow.setOrientation(LinearLayout.HORIZONTAL);
        for (int i = 0; i < Filter.values().length; i++) {
            final Filter filter = Filter.values()[i];
            TextView cell = createCell(filter.label);
            filterCells[i] = cell;
            cell.setOnClickListener(v -> {
                if (activeFilters.contains(filter)) {
                    activeFilters.remove(filter);
                } else {
                    activeFilters.add(filter);
                }
                updateFilterCells();
                applyFiltersAndSort();
            });
            cell.setOnLongClickListener(v -> {
                if (filter == Filter.PHOTO) {
                    if (archiveMode) {
                        Toast.makeText(this, "请长按“录屏”将选中媒体移出归档", Toast.LENGTH_SHORT).show();
                    } else if (!selectionMode || selectedUris.isEmpty()) {
                        Toast.makeText(this, "请先长按媒体进入多选", Toast.LENGTH_SHORT).show();
                    } else if (internalMode) {
                        restoreSelectedInternalMedia();
                    } else {
                        transferSelectedMediaToInternal();
                    }
                    return true;
                }
                if (filter == Filter.SCREENSHOT) {
                    if (internalMode) leaveInternalMedia();
                    else enterInternalMedia();
                    return true;
                }
                if (filter == Filter.VIDEO) {
                    toggleArchiveMode();
                    return true;
                }
                if (filter == Filter.RECORDING) {
                    if (!selectionMode || selectedUris.isEmpty()) {
                        Toast.makeText(this, "请先长按媒体进入多选", Toast.LENGTH_SHORT).show();
                    } else if (internalMode) {
                        moveSelectedInternalArchive();
                    } else if (archiveMode) {
                        restoreSelectedExternalArchive();
                    } else {
                        archiveSelectedExternalMedia();
                    }
                    return true;
                }
                return false;
            });
            topRow.addView(cell, new LinearLayout.LayoutParams(0, dp(60), 1f));
        }
        controls.addView(topRow, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(60)));

        bottomRow = new LinearLayout(this);
        bottomRow.setOrientation(LinearLayout.HORIZONTAL);

        bottomCells[0] = createCell("刷");
        bottomCells[0].setOnClickListener(v -> {
            if (selectionMode) exitSelectionMode();
            else if (archiveMode) toggleArchiveMode();
            else if (internalMode) leaveInternalMedia();
            else requestMissingPermissionsOrLoad();
        });
        bottomCells[1] = createCell("5");
        bottomCells[1].setOnClickListener(v -> {
            if (selectionMode) {
                if (selectedUris.size() == visibleMedia.size()) selectedUris.clear();
                else for (MediaItem item : visibleMedia) selectedUris.add(item.uri);
                updateSelectionUi(); return;
            }
            columnCount = columnCount == 5 ? 10 : 5;
            mediaGrid.setNumColumns(columnCount);
            bottomCells[1].setText(String.valueOf(columnCount));
            mediaAdapter.notifyDataSetChanged();
        });
        bottomCells[2] = createCell("0");
        bottomCells[2].setClickable(false);
        bottomCells[2].setFocusable(false);
        bottomCells[3] = createCell("新旧");
        bottomCells[3].setOnClickListener(v -> {
            if (selectionMode) { deleteSelectedMedia(); return; }
            sortBySize = !sortBySize;
            bottomCells[3].setText(sortBySize ? "大小" : "新旧");
            applyFiltersAndSort();
        });

        for (TextView cell : bottomCells) {
            bottomRow.addView(cell, new LinearLayout.LayoutParams(0, dp(60), 1f));
        }
        controls.addView(bottomRow, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(60)));

        FrameLayout.LayoutParams controlsParams = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.CENTER);
        root.addView(controls, controlsParams);

        setContentView(root);
        updateFilterCells();
        updateModeIndicatorCells();
    }

    private void enterInternalMedia() {
        if (internalMode) return;
        internalMode = true;
        archiveMode = false;
        selectionMode = false;
        selectedUris.clear();
        activeFilters.clear();
        updateFilterCells();
        updateSelectionUi();
        loadInternalMedia();
    }

    private void leaveInternalMedia() {
        if (!internalMode) return;
        internalMode = false;
        archiveMode = false;
        selectionMode = false;
        selectedUris.clear();
        activeFilters.clear();
        updateFilterCells();
        updateSelectionUi();
        loadMedia();
    }

    private void toggleArchiveMode() {
        if (transferInProgress) return;
        archiveMode = !archiveMode;
        selectionMode = false;
        selectedUris.clear();
        activeFilters.clear();
        updateFilterCells();
        updateSelectionUi();
        if (archiveMode) loadArchiveMedia();
        else if (internalMode) loadInternalMedia();
        else loadMedia();
    }

    private void loadInternalMedia() {
        loadLocalMedia("private_media", true, false);
    }

    private void loadArchiveMedia() {
        if (internalMode) {
            loadLocalMedia("internal_archive", true, true);
        } else {
            loadExternalArchiveMedia();
        }
    }

    private String externalArchivePath(boolean video) {
        return video ? "Movies/M61207 Archive/" : "Pictures/M61207 Archive/";
    }

    private boolean isExternalArchivePath(String path, boolean video) {
        return externalArchivePath(video).equalsIgnoreCase(normalizeMediaPath(path, video));
    }

    private android.content.SharedPreferences externalArchivePreferences() {
        return getSharedPreferences("external_archive_locations", MODE_PRIVATE);
    }

    private void loadExternalArchiveMedia() {
        final boolean readImages = canReadImages();
        final boolean readVideos = canReadVideos();
        mediaExecutor.execute(() -> {
            migrateLegacyExternalArchive();
            ArrayList<MediaItem> loaded = new ArrayList<>();
            if (readImages) queryImages(loaded, true);
            if (readVideos) queryVideos(loaded, true);
            runOnUiThread(() -> {
                if (internalMode || !archiveMode) return;
                allMedia.clear();
                allMedia.addAll(loaded);
                applyFiltersAndSort();
            });
        });
    }

    // Migrate archives created by older builds from app-private storage into shared media storage.
    private void migrateLegacyExternalArchive() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) return;
        File directory = new File(getFilesDir(), "external_archive");
        File[] files = directory.listFiles();
        if (files == null) return;
        ContentResolver resolver = getContentResolver();
        for (File file : files) {
            if (!file.isFile() || file.getName().endsWith(".meta") || file.length() <= 0) continue;
            Properties metadata = readInternalMetadata(file);
            String name = metadata.getProperty("displayName", extractOriginalName(file.getName()));
            String extension = "";
            int dot = name.lastIndexOf('.');
            if (dot > 0) extension = name.substring(dot + 1).toLowerCase(Locale.ROOT);
            String mime = android.webkit.MimeTypeMap.getSingleton().getMimeTypeFromExtension(extension);
            if (mime == null || (!mime.startsWith("image/") && !mime.startsWith("video/"))) continue;
            boolean video = mime.startsWith("video/");
            Uri collection = video ? MediaStore.Video.Media.EXTERNAL_CONTENT_URI
                    : MediaStore.Images.Media.EXTERNAL_CONTENT_URI;
            ContentValues values = new ContentValues();
            values.put(MediaStore.MediaColumns.DISPLAY_NAME, name);
            values.put(MediaStore.MediaColumns.MIME_TYPE, mime);
            values.put(MediaStore.MediaColumns.RELATIVE_PATH, externalArchivePath(video));
            values.put(MediaStore.MediaColumns.IS_PENDING, 1);
            Uri inserted = null;
            try {
                inserted = resolver.insert(collection, values);
                if (inserted == null) continue;
                long copied = 0L;
                try (InputStream input = new FileInputStream(file);
                     OutputStream output = resolver.openOutputStream(inserted, "w")) {
                    if (output == null) throw new IOException("Archive destination unavailable");
                    byte[] buffer = new byte[64 * 1024];
                    int read;
                    while ((read = input.read(buffer)) != -1) {
                        output.write(buffer, 0, read);
                        copied += read;
                    }
                    output.flush();
                }
                if (copied != file.length()) throw new IOException("Incomplete archive migration");
                ContentValues publish = new ContentValues();
                publish.put(MediaStore.MediaColumns.IS_PENDING, 0);
                if (resolver.update(inserted, publish, null, null) <= 0) {
                    throw new IOException("Unable to publish migrated archive");
                }
                String originalPath = normalizeMediaPath(metadata.getProperty("relativePath"), video);
                externalArchivePreferences().edit().putString(inserted.toString(), originalPath).apply();
                deleteLocalMediaFile(file);
            } catch (Exception ignored) {
                if (inserted != null) {
                    try { resolver.delete(inserted, null, null); } catch (Exception ignoredAgain) { }
                }
            }
        }
    }

    private void loadLocalMedia(String directoryName, boolean expectedInternalMode,
                                boolean expectedArchiveMode) {
        mediaExecutor.execute(() -> {
            ArrayList<MediaItem> loaded = new ArrayList<>();
            File directory = new File(getFilesDir(), directoryName);
            File[] files = directory.listFiles();
            if (files != null) {
                for (File file : files) {
                    if (!file.isFile() || file.length() <= 0) continue;
                    String storedName = file.getName();
                    int dot = storedName.lastIndexOf('.');
                    String extension = dot >= 0 && dot < storedName.length() - 1
                            ? storedName.substring(dot + 1).toLowerCase(Locale.ROOT) : "";
                    String mime = android.webkit.MimeTypeMap.getSingleton()
                            .getMimeTypeFromExtension(extension);
                    if (mime == null || (!mime.startsWith("image/") && !mime.startsWith("video/"))) continue;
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
                        loaded.add(new MediaItem(uri, mime, name, id,
                                file.lastModified() / 1000L, file.length(), flags,
                                file, name, relativePath));
                    } catch (IllegalArgumentException ignored) {
                        // Ignore files outside the configured private directories.
                    }
                }
            }
            runOnUiThread(() -> {
                if (internalMode != expectedInternalMode || archiveMode != expectedArchiveMode) return;
                allMedia.clear();
                allMedia.addAll(loaded);
                applyFiltersAndSort();
            });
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
        for (int i = 0; i < filters.length; i++) {
            applyCellActiveIndicator(filterCells[i], activeFilters.contains(filters[i]));
        }
    }

    private void updateModeIndicatorCells() {
        int activeIndex;
        if (internalMode) {
            activeIndex = archiveMode ? 3 : 2;
        } else {
            activeIndex = archiveMode ? 1 : 0;
        }
        for (int i = 0; i < bottomCells.length; i++) {
            applyCellActiveIndicator(bottomCells[i], i == activeIndex);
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
            bottomCells[2].setText("已选" + selectedUris.size());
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
            // A long-press owns the gesture until the finger is lifted.
            return true;
        }

        // Merely moving a finger over the grid is left to GridView so normal scrolling
        // and fling gestures continue to work, including while selection mode is active.
        if (action == MotionEvent.ACTION_DOWN) {
            touchDownRawX = event.getRawX();
            touchDownRawY = event.getRawY();
        } else if (action == MotionEvent.ACTION_UP || action == MotionEvent.ACTION_CANCEL) {
            touchDownRawX = Float.NaN;
            touchDownRawY = Float.NaN;
        }

        return super.dispatchTouchEvent(event);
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
        if (selectionMode) {
            bottomCells[0].setText("退");
            bottomCells[1].setText("全选");
            bottomCells[2].setText("已选" + selectedUris.size());
            bottomCells[3].setText("删除");
        } else {
            bottomCells[0].setText((internalMode || archiveMode) ? "返" : "刷");
            bottomCells[1].setText(String.valueOf(columnCount));
            bottomCells[2].setText(String.valueOf(visibleMedia.size()));
            bottomCells[3].setText(sortBySize ? "大小" : "新旧");
        }
        if (moveProgressActive) {
            bottomCells[2].setText(moveProgressCompleted + "/" + moveProgressTotal);
        }
        updateModeIndicatorCells();
        // Selection changes affect only the outline. Do not rebind the grid or reload
        // thumbnails just to update a check/selection state.
        refreshVisibleSelectionTiles();
    }

    private void startMoveProgress(int total) {
        moveProgressActive = true;
        moveProgressCompleted = 0;
        moveProgressTotal = Math.max(1, total);
        lastMoveProgressDispatch = 0L;
        updateSelectionUi();
    }

    private void updateMoveProgress(int completed) {
        final int current = Math.max(0, Math.min(completed, moveProgressTotal));
        long now = android.os.SystemClock.uptimeMillis();
        if (current < moveProgressTotal && current > 1
                && now - lastMoveProgressDispatch < 120L) return;
        lastMoveProgressDispatch = now;
        runOnUiThread(() -> {
            if (!moveProgressActive || bottomCells[2] == null) return;
            moveProgressCompleted = current;
            bottomCells[2].setText(current + "/" + moveProgressTotal);
        });
    }

    private void finishMoveProgress() {
        moveProgressActive = false;
        moveProgressCompleted = 0;
        moveProgressTotal = 0;
        lastMoveProgressDispatch = 0L;
    }

    private boolean hasMediaManagementAccess() {
        return Build.VERSION.SDK_INT >= Build.VERSION_CODES.S
                && MediaStore.canManageMedia(this);
    }

    private void startMediaDeleteRequest(List<Uri> uris, int requestCode) throws Exception {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S && !hasMediaManagementAccess()) {
            Toast.makeText(this, "未启用免确认删除权限，仍需系统确认", Toast.LENGTH_SHORT).show();
        }
        android.app.PendingIntent request = MediaStore.createDeleteRequest(getContentResolver(), uris);
        startIntentSenderForResult(request.getIntentSender(), requestCode, null, 0, 0, 0);
    }

    private void deleteSelectedMedia() {
        if (internalMode) {
            deleteSelectedInternalMedia();
            return;
        }
        if (archiveMode) {
            deleteSelectedExternalArchiveMedia();
            return;
        }
        if (selectedUris.isEmpty()) {
            Toast.makeText(this, "请先选择媒体", Toast.LENGTH_SHORT).show(); return;
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                startMediaDeleteRequest(new ArrayList<>(selectedUris), REQUEST_DELETE);
            } catch (Exception e) {
                Toast.makeText(this, "无法发起删除授权", Toast.LENGTH_SHORT).show();
            }
        } else {
            int deleted = 0;
            for (Uri uri : new ArrayList<>(selectedUris)) {
                try { if (getContentResolver().delete(uri, null, null) > 0) deleted++; }
                catch (SecurityException ignored) { }
            }
            Toast.makeText(this, "已删除 " + deleted + " 项", Toast.LENGTH_SHORT).show();
            exitSelectionMode(); loadMedia();
        }
    }

    private void deleteSelectedExternalArchiveMedia() {
        ArrayList<Uri> uris = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri) && item.internalFile == null) uris.add(item.uri);
        }
        if (uris.isEmpty()) {
            Toast.makeText(this, "请先选择外部归档媒体", Toast.LENGTH_SHORT).show();
            return;
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                pendingExternalArchiveDeleteUris.clear();
                pendingExternalArchiveDeleteUris.addAll(uris);
                startMediaDeleteRequest(uris, REQUEST_DELETE_EXTERNAL_ARCHIVE);
            } catch (Exception e) {
                pendingExternalArchiveDeleteUris.clear();
                Toast.makeText(this, "无法发起删除授权", Toast.LENGTH_SHORT).show();
            }
        } else {
            int deleted = 0;
            for (Uri uri : uris) {
                try {
                    if (getContentResolver().delete(uri, null, null) > 0) {
                        deleted++;
                        externalArchivePreferences().edit().remove(uri.toString()).apply();
                    }
                } catch (SecurityException ignored) { }
            }
            exitSelectionMode();
            Toast.makeText(this, "已直接删除 " + deleted + " 项", Toast.LENGTH_SHORT).show();
            loadArchiveMedia();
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
            int restored = 0;
            int failed = 0;
            int processed = 0;
            for (MediaItem item : chosen) {
                if (restoreInternalItem(item)) restored++;
                else failed++;
                updateMoveProgress(++processed);
            }
            final int restoredCount = restored;
            final int failedCount = failed;
            runOnUiThread(() -> {
                transferInProgress = false;
                selectionMode = false;
                selectedUris.clear();
                finishMoveProgress();
                updateSelectionUi();
                loadInternalMedia();
                String message = "已恢复 " + restoredCount + " 项到系统媒体库";
                if (failedCount > 0) message += "，失败 " + failedCount + " 项仍保留在内部空间";
                Toast.makeText(this, message, Toast.LENGTH_LONG).show();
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
            int deleted = 0;
            for (File file : files) if (deleteLocalMediaFile(file)) deleted++;
            final int count = deleted;
            runOnUiThread(() -> {
                Toast.makeText(this, "已直接删除 " + count + " 项", Toast.LENGTH_SHORT).show();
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

    private void archiveSelectedExternalMedia() {
        if (internalMode || archiveMode || transferInProgress) return;
        ArrayList<MediaItem> chosen = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri) && item.internalFile == null) chosen.add(item);
        }
        if (chosen.isEmpty()) {
            Toast.makeText(this, "请先选择外部媒体", Toast.LENGTH_SHORT).show();
            return;
        }
        startExternalArchiveMove(chosen, true);
    }

    private void restoreSelectedExternalArchive() {
        if (internalMode || !archiveMode || transferInProgress) return;
        ArrayList<MediaItem> chosen = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri) && item.internalFile == null) chosen.add(item);
        }
        if (chosen.isEmpty()) {
            Toast.makeText(this, "请先选择外部归档媒体", Toast.LENGTH_SHORT).show();
            return;
        }
        startExternalArchiveMove(chosen, false);
    }

    private void startExternalArchiveMove(ArrayList<MediaItem> chosen, boolean toArchive) {
        pendingExternalArchiveItems.clear();
        pendingExternalArchiveItems.addAll(chosen);
        pendingExternalArchiveToArchive = toArchive;
        if (toArchive) {
            android.content.SharedPreferences.Editor editor = externalArchivePreferences().edit();
            for (MediaItem item : chosen) {
                editor.putString(item.uri.toString(),
                        normalizeMediaPath(item.originalRelativePath, item.mimeType.startsWith("video/")));
            }
            editor.apply();
        }
        transferInProgress = true;
        selectionMode = false;
        selectedUris.clear();
        startMoveProgress(chosen.size());
        updateSelectionUi();
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                ArrayList<Uri> uris = new ArrayList<>();
                for (MediaItem item : chosen) uris.add(item.uri);
                android.app.PendingIntent request = MediaStore.createWriteRequest(getContentResolver(), uris);
                startIntentSenderForResult(request.getIntentSender(),
                        REQUEST_EXTERNAL_ARCHIVE_MOVE, null, 0, 0, 0);
                Toast.makeText(this,
                        toArchive ? "请授权将媒体移动到手机共享存储的外部归档目录"
                                : "请授权将媒体移回原共享存储目录",
                        Toast.LENGTH_LONG).show();
            } catch (Exception e) {
                cancelExternalArchiveMove("无法发起外部归档授权");
            }
        } else {
            performExternalArchiveMove();
        }
    }

    private void performExternalArchiveMove() {
        final ArrayList<MediaItem> items = new ArrayList<>(pendingExternalArchiveItems);
        final boolean toArchive = pendingExternalArchiveToArchive;
        mediaExecutor.execute(() -> {
            int moved = 0;
            int failed = 0;
            int processed = 0;
            android.content.IntentSender recoverableIntent = null;
            for (MediaItem item : items) {
                try {
                    String targetPath = toArchive
                            ? externalArchivePath(item.mimeType.startsWith("video/"))
                            : normalizeMediaPath(item.originalRelativePath,
                                    item.mimeType.startsWith("video/"));
                    ContentValues values = new ContentValues();
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                        values.put(MediaStore.MediaColumns.RELATIVE_PATH, targetPath);
                    } else {
                        File targetDirectory = new File(Environment.getExternalStorageDirectory(), targetPath);
                        if (!targetDirectory.exists() && !targetDirectory.mkdirs()) {
                            throw new IOException("Unable to create shared archive directory");
                        }
                        values.put(MediaStore.MediaColumns.DATA,
                                new File(targetDirectory, item.displayName).getAbsolutePath());
                    }
                    if (getContentResolver().update(item.uri, values, null, null) > 0) {
                        moved++;
                        if (!toArchive) {
                            externalArchivePreferences().edit().remove(item.uri.toString()).apply();
                        }
                    } else {
                        failed++;
                        if (toArchive) externalArchivePreferences().edit().remove(item.uri.toString()).apply();
                    }
                } catch (android.app.RecoverableSecurityException e) {
                    recoverableIntent = e.getUserAction().getActionIntent().getIntentSender();
                    break;
                } catch (Exception e) {
                    failed++;
                    if (toArchive) externalArchivePreferences().edit().remove(item.uri.toString()).apply();
                }
                updateMoveProgress(++processed);
            }
            final int movedCount = moved;
            final int failedCount = failed;
            final android.content.IntentSender action = recoverableIntent;
            runOnUiThread(() -> {
                if (action != null) {
                    try {
                        startMoveProgress(items.size());
                        startIntentSenderForResult(action, REQUEST_EXTERNAL_ARCHIVE_MOVE,
                                null, 0, 0, 0);
                        return;
                    } catch (Exception ignored) { }
                }
                finishExternalArchiveMove(movedCount, failedCount);
            });
        });
    }

    private void cancelExternalArchiveMove(String message) {
        // Keep any saved original paths: a batch may have partially moved before a
        // recoverable permission prompt was cancelled. Unmoved media are filtered
        // out of the archive view and a later move safely overwrites their entry.
        pendingExternalArchiveItems.clear();
        transferInProgress = false;
        selectionMode = false;
        selectedUris.clear();
        finishMoveProgress();
        updateSelectionUi();
        Toast.makeText(this, message, Toast.LENGTH_LONG).show();
        if (archiveMode) loadArchiveMedia();
        else loadMedia();
    }

    private void finishExternalArchiveMove(int movedCount, int failedCount) {
        boolean toArchive = pendingExternalArchiveToArchive;
        pendingExternalArchiveItems.clear();
        transferInProgress = false;
        selectionMode = false;
        selectedUris.clear();
        finishMoveProgress();
        updateSelectionUi();
        String message = (toArchive ? "已移入外部归档 " : "已移出外部归档 ") + movedCount + " 项";
        if (failedCount > 0) message += "，失败 " + failedCount + " 项";
        Toast.makeText(this, message, Toast.LENGTH_LONG).show();
        if (archiveMode) loadArchiveMedia();
        else loadMedia();
    }

    private void moveSelectedInternalArchive() {
        if (!internalMode || transferInProgress) return;
        ArrayList<MediaItem> chosen = new ArrayList<>();
        for (MediaItem item : allMedia) {
            if (selectedUris.contains(item.uri) && item.internalFile != null) chosen.add(item);
        }
        if (chosen.isEmpty()) {
            Toast.makeText(this, "请先选择内部媒体", Toast.LENGTH_SHORT).show();
            return;
        }
        boolean movingIntoArchive = !archiveMode;
        File destinationDirectory = new File(getFilesDir(),
                movingIntoArchive ? "internal_archive" : "private_media");
        transferInProgress = true;
        startMoveProgress(chosen.size());
        Toast.makeText(this, movingIntoArchive ? "正在移入内部归档…" : "正在移出内部归档…",
                Toast.LENGTH_SHORT).show();
        mediaExecutor.execute(() -> {
            int moved = 0;
            int processed = 0;
            for (MediaItem item : chosen) {
                if (moveLocalMediaFile(item.internalFile, destinationDirectory)) moved++;
                updateMoveProgress(++processed);
            }
            final int movedCount = moved;
            runOnUiThread(() -> {
                transferInProgress = false;
                selectionMode = false;
                selectedUris.clear();
                finishMoveProgress();
                updateSelectionUi();
                if (archiveMode) loadArchiveMedia();
                else loadInternalMedia();
                Toast.makeText(this,
                        (movingIntoArchive ? "已移入内部归档 " : "已移出内部归档 ") + movedCount + " 项",
                        Toast.LENGTH_LONG).show();
            });
        });
    }

    private void transferSelectedMediaToInternal() {
        if (internalMode || transferInProgress) return;
        if (selectedUris.isEmpty()) {
            Toast.makeText(this, "请先选择媒体", Toast.LENGTH_SHORT).show();
            return;
        }
        ArrayList<MediaItem> chosen = new ArrayList<>();
        for (MediaItem item : allMedia) if (selectedUris.contains(item.uri)) chosen.add(item);
        if (chosen.isEmpty()) {
            Toast.makeText(this, "没有可转移的媒体", Toast.LENGTH_SHORT).show();
            return;
        }

        transferInProgress = true;
        startMoveProgress(chosen.size());
        Toast.makeText(this, "正在转移到 APP 内部空间…", Toast.LENGTH_SHORT).show();
        mediaExecutor.execute(() -> {
            ArrayList<Uri> copiedSources = new ArrayList<>();
            int failed = 0;
            File directory = new File(getFilesDir(), "private_media");
            if (!directory.exists() && !directory.mkdirs()) {
                failed = chosen.size();
                updateMoveProgress(chosen.size());
            } else {
                int processed = 0;
                for (MediaItem item : chosen) {
                    String safeName = item.displayName == null ? "media" : item.displayName;
                    safeName = safeName.replace('/', '_').replace('\\', '_').trim();
                    if (safeName.isEmpty()) safeName = "media";
                    File destination = new File(directory, System.currentTimeMillis() + "_"
                            + UUID.randomUUID().toString().substring(0, 8) + "_" + safeName);
                    boolean complete = false;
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
                        complete = true;
                    } catch (Exception ignored) {
                        // Never remove a source unless its private copy was verified.
                    }
                    if (complete) {
                        writeInternalMetadata(destination, item);
                        copiedSources.add(item.uri);
                    } else {
                        if (destination.exists()) destination.delete();
                        failed++;
                    }
                    updateMoveProgress(++processed);
                }
            }
            final int failureCount = failed;
            runOnUiThread(() -> finishTransferToInternal(copiedSources, failureCount));
        });
    }

    private void finishTransferToInternal(ArrayList<Uri> copiedSources, int failedCount) {
        transferInProgress = false;
        finishMoveProgress();
        if (copiedSources.isEmpty()) {
            Toast.makeText(this, "转移失败，原媒体未删除", Toast.LENGTH_LONG).show();
            updateSelectionUi();
            return;
        }
        internalMode = true;
        selectionMode = false;
        selectedUris.clear();
        activeFilters.clear();
        updateFilterCells();
        updateSelectionUi();
        loadInternalMedia();
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            try {
                startMediaDeleteRequest(copiedSources, REQUEST_TRANSFER_DELETE);
                String message = failedCount == 0
                        ? "已复制到内部空间，请确认移除原件"
                        : "部分媒体已导入，请确认移除原件；失败 " + failedCount + " 项";
                Toast.makeText(this, message, Toast.LENGTH_LONG).show();
            } catch (Exception ignored) {
                Toast.makeText(this, "已导入内部空间，原件保留", Toast.LENGTH_LONG).show();
            }
        } else {
            int deleted = 0;
            for (Uri uri : copiedSources) {
                try {
                    if (getContentResolver().delete(uri, null, null) > 0) deleted++;
                } catch (SecurityException ignored) { }
            }
            String message = "已导入内部空间，成功移除原件 " + deleted + " 项";
            if (failedCount > 0) message += "，导入失败 " + failedCount + " 项";
            Toast.makeText(this, message, Toast.LENGTH_LONG).show();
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
        } else if (requestCode == REQUEST_EXTERNAL_ARCHIVE_MOVE) {
            if (resultCode == RESULT_OK) {
                performExternalArchiveMove();
            } else {
                cancelExternalArchiveMove("未获得移动授权，媒体仍保留在原位置");
            }
        } else if (requestCode == REQUEST_DELETE_EXTERNAL_ARCHIVE) {
            if (resultCode == RESULT_OK) {
                for (Uri uri : pendingExternalArchiveDeleteUris) {
                    externalArchivePreferences().edit().remove(uri.toString()).apply();
                }
                Toast.makeText(this, "外部归档媒体已删除", Toast.LENGTH_SHORT).show();
            } else {
                Toast.makeText(this, "已取消删除", Toast.LENGTH_SHORT).show();
            }
            pendingExternalArchiveDeleteUris.clear();
            exitSelectionMode();
            loadArchiveMedia();
        } else if (requestCode == REQUEST_TRANSFER_DELETE) {
            if (resultCode == RESULT_OK) {
                Toast.makeText(this, "媒体已转移到 APP 内部空间", Toast.LENGTH_LONG).show();
            } else {
                Toast.makeText(this, "内部副本已保存，原媒体保留", Toast.LENGTH_LONG).show();
            }
            if (internalMode) loadInternalMedia();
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
            if (readImages) queryImages(loaded, false);
            if (readVideos) queryVideos(loaded, false);

            runOnUiThread(() -> {
                if (internalMode || archiveMode) return;
                allMedia.clear();
                allMedia.addAll(loaded);
                applyFiltersAndSort();
            });
        });
    }

    private void queryImages(List<MediaItem> output, boolean archiveOnly) {
        queryCollection(MediaStore.Images.Media.EXTERNAL_CONTENT_URI,
                MediaStore.Images.Media._ID, false, archiveOnly, output);
    }

    private void queryVideos(List<MediaItem> output, boolean archiveOnly) {
        queryCollection(MediaStore.Video.Media.EXTERNAL_CONTENT_URI,
                MediaStore.Video.Media._ID, true, archiveOnly, output);
    }

    private void queryCollection(Uri collection, String idColumn, boolean isVideo,
                                 boolean archiveOnly, List<MediaItem> output) {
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

                boolean inExternalArchive = isExternalArchivePath(path, isVideo);
                if (archiveOnly != inExternalArchive) continue;

                String combined = (name + " " + path).toLowerCase(Locale.ROOT);
                int flags;
                if (isVideo) {
                    flags = isScreenRecording(combined) ? FLAG_RECORDING : FLAG_VIDEO;
                } else {
                    flags = isScreenshot(combined) ? FLAG_SCREENSHOT : FLAG_PHOTO;
                }

                Uri itemUri = ContentUris.withAppendedId(collection, id);
                String originalRelativePath = normalizeMediaPath(path, isVideo);
                if (archiveOnly) {
                    originalRelativePath = externalArchivePreferences().getString(
                            itemUri.toString(), defaultMediaPath(isVideo));
                }
                output.add(new MediaItem(itemUri, mime, name, id, date, size, flags,
                        null, name, normalizeMediaPath(originalRelativePath, isVideo)));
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
        if (mediaAdapter != null) mediaAdapter.notifyDataSetChanged();
        if (bottomCells[2] != null && !selectionMode && !moveProgressActive) {
            bottomCells[2].setText(String.valueOf(visibleMedia.size()));
        }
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
                // A recycled tile must not briefly show the previous media, but a tile
                // rebound to the same URI keeps its already-rendered thumbnail.
                tile.thumbnail.setImageDrawable(null);
                tile.displayedThumbnail = null;
            }

            boolean isVideo = item.mimeType != null && item.mimeType.startsWith("video/");
            tile.fileSize.setVisibility(isVideo ? View.VISIBLE : View.GONE);
            if (isVideo) {
                tile.fileSize.setTextSize(columnCount >= 10 ? 9f : 11f);
                tile.fileSize.setText(formatVideoFileSize(item.size));
            }

            int width = Math.max(1, getResources().getDisplayMetrics().widthPixels / columnCount);
            int height = Math.max(1, Math.round(width * 16f / 9f));
            Bitmap cachedThumbnail = thumbnailCache.get(key);
            if (cachedThumbnail != null) {
                if (tile.displayedThumbnail != cachedThumbnail) {
                    tile.thumbnail.setImageBitmap(cachedThumbnail);
                    tile.displayedThumbnail = cachedThumbnail;
                }
            } else {
                final MediaTile targetTile = tile;
                // Do not clear or replace an already displayed thumbnail when a routine
                // adapter rebind concerns the same media item.
                thumbnailExecutor.execute(() -> {
                    Bitmap bitmap = loadThumbnail(item, width, height);
                    if (bitmap != null) {
                        thumbnailCache.put(key, bitmap);
                        runOnUiThread(() -> {
                            if (key.equals(targetTile.boundKey)) {
                                targetTile.thumbnail.setImageBitmap(bitmap);
                                targetTile.displayedThumbnail = bitmap;
                            }
                        });
                    }
                });
            }
            return tile;
        }
    }

    private Bitmap loadThumbnail(MediaItem item, int width, int height) {
        if (item.internalFile != null) {
            if (item.mimeType.startsWith("video/")) {
                MediaMetadataRetriever retriever = new MediaMetadataRetriever();
                try {
                    retriever.setDataSource(item.internalFile.getAbsolutePath());
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O_MR1) {
                        return retriever.getScaledFrameAtTime(1_000_000L,
                                MediaMetadataRetriever.OPTION_CLOSEST_SYNC, width, height);
                    }
                    return retriever.getFrameAtTime(1_000_000L,
                            MediaMetadataRetriever.OPTION_CLOSEST_SYNC);
                } catch (Exception ignored) {
                    return null;
                } finally {
                    try { retriever.release(); } catch (Exception ignored) { }
                }
            }
            return decodeFallback(item, width, height);
        }
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                return getContentResolver().loadThumbnail(item.uri,
                        new Size(width, height), null);
            }
            if (item.mimeType.startsWith("video/")) {
                return MediaStore.Video.Thumbnails.getThumbnail(
                        getContentResolver(), item.id,
                        MediaStore.Video.Thumbnails.MINI_KIND, null);
            }
            return MediaStore.Images.Thumbnails.getThumbnail(
                    getContentResolver(), item.id,
                    MediaStore.Images.Thumbnails.MINI_KIND, null);
        } catch (Exception ignored) {
            // Never run the generic bitmap decoder against a video file. Large videos can
            // be hundreds of gigabytes; a failed thumbnail request should fail closed.
            if (item.mimeType != null && item.mimeType.startsWith("video/")) return null;
            return decodeFallback(item, width, height);
        }
    }

    private Bitmap decodeFallback(MediaItem item, int width, int height) {
        try (InputStream stream = getContentResolver().openInputStream(item.uri)) {
            if (stream == null) return null;
            BitmapFactory.Options bounds = new BitmapFactory.Options();
            bounds.inJustDecodeBounds = true;
            BitmapFactory.decodeStream(stream, null, bounds);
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
        if (archiveMode) {
            toggleArchiveMode();
            return;
        }
        if (internalMode) {
            leaveInternalMedia();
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
