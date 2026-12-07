package com.nkjeff.m61207;

import android.Manifest;
import android.app.Activity;
import android.content.ContentUris;
import android.content.ContentResolver;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.database.Cursor;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Color;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.provider.MediaStore;
import android.util.Size;
import android.view.Gravity;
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

import java.io.InputStream;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.EnumSet;
import java.util.List;
import java.util.Locale;
import java.util.HashSet;
import java.util.Set;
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

    private enum Filter {
        PHOTO("照片", FLAG_PHOTO),
        SCREENSHOT("截屏", FLAG_SCREENSHOT),
        VIDEO("视频", FLAG_VIDEO),
        RECORDING("录屏", FLAG_RECORDING);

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

        MediaItem(Uri uri, String mimeType, String displayName, long id,
                  long dateAdded, long size, int flags) {
            this.uri = uri;
            this.mimeType = mimeType;
            this.displayName = displayName;
            this.id = id;
            this.dateAdded = dateAdded;
            this.size = size;
            this.flags = flags;
        }
    }

    private final EnumSet<Filter> activeFilters = EnumSet.noneOf(Filter.class);
    private final ExecutorService mediaExecutor = Executors.newFixedThreadPool(2);
    private final List<MediaItem> allMedia = new ArrayList<>();
    private final List<MediaItem> visibleMedia = new ArrayList<>();
    private final Set<Uri> selectedUris = new HashSet<>();

    private FrameLayout root;
    private LinearLayout topRow;
    private LinearLayout bottomRow;
    private GridView mediaGrid;
    private MediaAdapter mediaAdapter;
    private final TextView[] filterCells = new TextView[4];
    private final TextView[] bottomCells = new TextView[4];

    private int columnCount = 5;
    private boolean useOr = true;
    private boolean sortBySize = false;
    private boolean selectionMode = false;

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
                if (!selectionMode) { selectionMode = true; selectedUris.clear(); }
                selectedUris.add(visibleMedia.get(position).uri);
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
            topRow.addView(cell, new LinearLayout.LayoutParams(0, dp(60), 1f));
        }
        controls.addView(topRow, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(60)));

        bottomRow = new LinearLayout(this);
        bottomRow.setOrientation(LinearLayout.HORIZONTAL);

        bottomCells[0] = createCell("刷新");
        bottomCells[0].setOnClickListener(v -> {
            if (selectionMode) exitSelectionMode(); else requestMissingPermissionsOrLoad();
        });
        bottomCells[1] = createCell("5列");
        bottomCells[1].setOnClickListener(v -> {
            if (selectionMode) {
                if (selectedUris.size() == visibleMedia.size()) selectedUris.clear();
                else for (MediaItem item : visibleMedia) selectedUris.add(item.uri);
                updateSelectionUi(); return;
            }
            columnCount = columnCount == 5 ? 10 : 5;
            mediaGrid.setNumColumns(columnCount);
            bottomCells[1].setText(columnCount + "列");
            mediaAdapter.notifyDataSetChanged();
        });
        bottomCells[2] = createCell("或");
        bottomCells[2].setOnClickListener(v -> {
            if (selectionMode) return;
            useOr = !useOr;
            bottomCells[2].setText(useOr ? "或" : "和");
            applyFiltersAndSort();
        });
        bottomCells[3] = createCell("新到旧");
        bottomCells[3].setOnClickListener(v -> {
            if (selectionMode) { deleteSelectedMedia(); return; }
            sortBySize = !sortBySize;
            bottomCells[3].setText(sortBySize ? "大到小" : "新到旧");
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
            boolean selected = activeFilters.contains(filters[i]);
            filterCells[i].setBackgroundColor(selected ? 0xCCFFFFFF : 0x99000000);
            filterCells[i].setTextColor(selected ? BLACK : WHITE);
        }
    }

    private void toggleSelection(MediaItem item) {
        if (selectedUris.contains(item.uri)) selectedUris.remove(item.uri);
        else selectedUris.add(item.uri);
        if (selectedUris.isEmpty()) selectionMode = false;
        updateSelectionUi();
    }

    private void exitSelectionMode() {
        selectionMode = false;
        selectedUris.clear();
        updateSelectionUi();
    }

    private void updateSelectionUi() {
        if (selectionMode) {
            bottomCells[0].setText("退出");
            bottomCells[1].setText("全选");
            bottomCells[2].setText("已选" + selectedUris.size());
            bottomCells[3].setText("删除");
        } else {
            bottomCells[0].setText("刷新");
            bottomCells[1].setText(columnCount + "列");
            bottomCells[2].setText(useOr ? "或" : "和");
            bottomCells[3].setText(sortBySize ? "大到小" : "新到旧");
        }
        if (mediaAdapter != null) mediaAdapter.notifyDataSetChanged();
    }

    private void deleteSelectedMedia() {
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
            int deleted = 0;
            for (Uri uri : new ArrayList<>(selectedUris)) {
                try { if (getContentResolver().delete(uri, null, null) > 0) deleted++; }
                catch (SecurityException ignored) { }
            }
            Toast.makeText(this, "已删除 " + deleted + " 项", Toast.LENGTH_SHORT).show();
            exitSelectionMode(); loadMedia();
        }
    }

    @Override
    protected void onActivityResult(int requestCode, int resultCode, Intent data) {
        super.onActivityResult(requestCode, resultCode, data);
        if (requestCode == REQUEST_DELETE) {
            if (resultCode == RESULT_OK) {
                Toast.makeText(this, "删除完成", Toast.LENGTH_SHORT).show();
                exitSelectionMode(); loadMedia();
            } else Toast.makeText(this, "已取消删除", Toast.LENGTH_SHORT).show();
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
        } else if (checkSelfPermission(Manifest.permission.READ_EXTERNAL_STORAGE)
                != PackageManager.PERMISSION_GRANTED) {
            requested.add(Manifest.permission.READ_EXTERNAL_STORAGE);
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
                allMedia.clear();
                allMedia.addAll(loaded);
                applyFiltersAndSort();
            });
        });
    }

    private void queryImages(List<MediaItem> output) {
        queryCollection(
                MediaStore.Images.Media.EXTERNAL_CONTENT_URI,
                MediaStore.Images.Media._ID,
                false,
                output
        );
    }

    private void queryVideos(List<MediaItem> output) {
        queryCollection(
                MediaStore.Video.Media.EXTERNAL_CONTENT_URI,
                MediaStore.Video.Media._ID,
                true,
                output
        );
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
                output.add(new MediaItem(itemUri, mime, name, id, date, size, flags));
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
        return value.contains("screenrecord")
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
            } else if (useOr) {
                matches = (item.flags & selectedMask) != 0;
            } else {
                matches = (item.flags & selectedMask) == selectedMask;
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
    }

    private void openMedia(MediaItem item) {
        Intent intent = new Intent(Intent.ACTION_VIEW);
        intent.setDataAndType(item.uri, item.mimeType);
        intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
        try {
            startActivity(intent);
        } catch (Exception ignored) {
            Intent chooser = Intent.createChooser(intent, null);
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
            ImageView tile;
            if (convertView instanceof ImageView) {
                tile = (ImageView) convertView;
            } else {
                tile = new ImageView(MainActivity.this) {
                    @Override
                    protected void onMeasure(int widthMeasureSpec, int heightMeasureSpec) {
                        int width = MeasureSpec.getSize(widthMeasureSpec);
                        int height = Math.round(width * 16f / 9f);
                        setMeasuredDimension(width, height);
                    }
                };
                tile.setScaleType(ImageView.ScaleType.CENTER_CROP);
                tile.setBackgroundColor(BLACK);
                tile.setLayoutParams(new AbsListView.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT));
            }

            MediaItem item = getItem(position);
            String key = item.uri.toString();
            tile.setTag(key);
            boolean selected = selectionMode && selectedUris.contains(item.uri);
            tile.setImageAlpha(selected ? 105 : 255);
            tile.setBackgroundColor(selected ? 0x66FFFFFF : BLACK);
            tile.setImageDrawable(null);

            int width = Math.max(1, getResources().getDisplayMetrics().widthPixels / columnCount);
            int height = Math.max(1, Math.round(width * 16f / 9f));
            final ImageView targetTile = tile;
            mediaExecutor.execute(() -> {
                Bitmap bitmap = loadThumbnail(item, width, height);
                if (bitmap != null) {
                    runOnUiThread(() -> {
                        Object currentTag = targetTile.getTag();
                        if (key.equals(currentTag)) targetTile.setImageBitmap(bitmap);
                    });
                }
            });
            return tile;
        }
    }

    private Bitmap loadThumbnail(MediaItem item, int width, int height) {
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
            try (InputStream input = getContentResolver().openInputStream(item.uri)) {
                if (input == null) return null;
                BitmapFactory.Options options = new BitmapFactory.Options();
                options.inJustDecodeBounds = true;
                // A second stream is used for bounds and sampled decoding.
                return decodeFallback(item, width, height);
            } catch (Exception ignoredAgain) {
                return null;
            }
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
    protected void onDestroy() {
        mediaExecutor.shutdownNow();
        super.onDestroy();
    }
}
