package com.nkjeff.m61207;

import android.app.Application;
import android.content.Context;
import android.os.Build;
import android.os.Process;
import android.util.Log;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Date;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Set;

public final class CrashReportApplication extends Application {
    private static final String TAG = "M61207-CrashReport";
    private static final String PREFS = "diagnostic_context";
    private static final String KEY_PROCESSED_EXITS = "processed_system_exits";
    private static final int MAX_TRACE_BYTES = 256 * 1024;
    private Thread.UncaughtExceptionHandler previousHandler;

    @Override
    protected void attachBaseContext(Context base) {
        super.attachBaseContext(base);
        installCrashHandler();
    }

    @Override
    public void onCreate() {
        super.onCreate();
        collectHistoricalProcessExits();
        recordOperation(this, "APP 已启动", null);
    }

    public static void recordOperation(Context context, String operation, String mediaName) {
        if (context == null) return;
        try {
            android.content.SharedPreferences.Editor editor = context
                    .getSharedPreferences(PREFS, Context.MODE_PRIVATE).edit()
                    .putString("last_operation", operation == null ? "" : operation)
                    .putLong("last_operation_time", System.currentTimeMillis());
            if (mediaName != null && !mediaName.trim().isEmpty()) {
                String safeName = mediaName.length() > 180
                        ? mediaName.substring(0, 180) : mediaName;
                editor.putString("last_media_name", safeName);
            } else {
                editor.remove("last_media_name");
            }
            editor.apply();
        } catch (Throwable ignored) {
            // Diagnostic context must never interfere with normal app work.
        }
    }

    private String getRecentContext() {
        try {
            android.content.SharedPreferences prefs =
                    getSharedPreferences(PREFS, MODE_PRIVATE);
            String operation = prefs.getString("last_operation", "未知");
            String mediaName = prefs.getString("last_media_name", "");
            long timestamp = prefs.getLong("last_operation_time", 0L);
            String time = timestamp > 0L
                    ? new SimpleDateFormat("yyyy-MM-dd HH:mm:ss.SSS Z",
                            Locale.US).format(new Date(timestamp))
                    : "未知";
            return "最近操作: " + operation + "\n"
                    + "操作时间: " + time + "\n"
                    + (mediaName.isEmpty() ? "" : "相关媒体: " + mediaName + "\n");
        } catch (Throwable ignored) {
            return "最近操作: 无法读取\n";
        }
    }

    private void installCrashHandler() {
        previousHandler = Thread.getDefaultUncaughtExceptionHandler();
        Thread.setDefaultUncaughtExceptionHandler((thread, throwable) -> {
            saveCrashReport(thread, throwable);
            if (previousHandler != null) {
                previousHandler.uncaughtException(thread, throwable);
            } else {
                Process.killProcess(Process.myPid());
                System.exit(10);
            }
        });
        Log.i(TAG, "Uncaught exception handler installed");
    }

    private void collectHistoricalProcessExits() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.R) return;
        try {
            android.app.ActivityManager activityManager =
                    (android.app.ActivityManager) getSystemService(ACTIVITY_SERVICE);
            if (activityManager == null) return;
            List<android.app.ApplicationExitInfo> exits =
                    activityManager.getHistoricalProcessExitReasons(getPackageName(), 0, 20);
            if (exits == null || exits.isEmpty()) return;

            android.content.SharedPreferences prefs =
                    getSharedPreferences(PREFS, MODE_PRIVATE);
            Set<String> stored = prefs.getStringSet(KEY_PROCESSED_EXITS,
                    java.util.Collections.emptySet());
            LinkedHashSet<String> processed = new LinkedHashSet<>(stored);
            ArrayList<String> newEntries = new ArrayList<>();

            for (android.app.ApplicationExitInfo exit : exits) {
                if (exit == null || exit.getPid() == Process.myPid()) continue;
                String processName = exit.getProcessName();
                if (processName != null && !processName.equals(getPackageName())
                        && !processName.startsWith(getPackageName() + ":")) continue;

                if (!isDiagnosticExitReason(exit.getReason())) continue;
                String id = exit.getTimestamp() + "|" + exit.getPid() + "|" + exit.getReason();
                if (processed.contains(id)) continue;

                StringBuilder entry = new StringBuilder();
                entry.append("\n========== Android 系统进程退出记录 ==========\n")
                        .append("时间: ").append(formatTime(exit.getTimestamp())).append('\n')
                        .append("应用版本: ").append(getAppVersion()).append('\n')
                        .append("设备: ").append(Build.MANUFACTURER).append(" ").append(Build.MODEL).append('\n')
                        .append("Android: ").append(Build.VERSION.RELEASE)
                        .append(" (SDK ").append(Build.VERSION.SDK_INT).append(")\n")
                        .append(getRecentContext())
                        .append("进程: ").append(processName).append('\n')
                        .append("PID: ").append(exit.getPid()).append('\n')
                        .append("退出原因: ").append(reasonName(exit.getReason()))
                        .append(" (").append(exit.getReason()).append(")\n")
                        .append("状态码: ").append(exit.getStatus()).append('\n')
                        .append("说明: ").append(exit.getDescription()).append('\n')
                        .append("PSS: ").append(exit.getPss()).append(" KB\n")
                        .append("RSS: ").append(exit.getRss()).append(" KB\n");

                String trace = readTrace(exit);
                if (!trace.isEmpty()) {
                    entry.append("\n----- Android 诊断 Trace（最多 256 KB）-----\n")
                            .append(trace).append('\n')
                            .append("----- Trace 结束 -----\n");
                }
                newEntries.add(entry.toString());
                processed.add(id);
            }

            if (newEntries.isEmpty()) return;
            File directory = new File(getFilesDir(), "crash_reports");
            if (!directory.exists() && !directory.mkdirs() && !directory.isDirectory()) {
                throw new java.io.IOException("Cannot create crash report directory");
            }
            File target = new File(directory, "latest-crash.txt");
            try (FileOutputStream output = new FileOutputStream(target, true)) {
                for (int i = newEntries.size() - 1; i >= 0; i--) {
                    output.write(newEntries.get(i).getBytes(StandardCharsets.UTF_8));
                }
                output.flush();
                output.getFD().sync();
            }

            while (processed.size() > 100) {
                String first = processed.iterator().next();
                processed.remove(first);
            }
            prefs.edit().putStringSet(KEY_PROCESSED_EXITS, processed).apply();
            Log.i(TAG, "Collected " + newEntries.size()
                    + " Android process exit record(s)");
        } catch (Throwable error) {
            Log.e(TAG, "Failed to collect Android process exit records", error);
        }
    }

    private boolean isDiagnosticExitReason(int reason) {
        switch (reason) {
            case android.app.ApplicationExitInfo.REASON_EXIT_SELF:
            case android.app.ApplicationExitInfo.REASON_PERMISSION_CHANGE:
            case android.app.ApplicationExitInfo.REASON_USER_REQUESTED:
            case android.app.ApplicationExitInfo.REASON_USER_STOPPED:
                return false;
            default:
                return true;
        }
    }

    private String readTrace(android.app.ApplicationExitInfo exit) {
        InputStream input = null;
        try {
            input = exit.getTraceInputStream();
            if (input == null) return "";
            ByteArrayOutputStream output = new ByteArrayOutputStream();
            byte[] buffer = new byte[8192];
            int total = 0;
            int read;
            while (total < MAX_TRACE_BYTES
                    && (read = input.read(buffer, 0,
                            Math.min(buffer.length, MAX_TRACE_BYTES - total))) != -1) {
                output.write(buffer, 0, read);
                total += read;
            }
            return new String(output.toByteArray(), StandardCharsets.UTF_8).trim();
        } catch (Throwable error) {
            Log.w(TAG, "Unable to read system diagnostic trace", error);
            return "";
        } finally {
            if (input != null) {
                try { input.close(); } catch (Exception ignored) { }
            }
        }
    }

    private String formatTime(long timestamp) {
        return new SimpleDateFormat("yyyy-MM-dd HH:mm:ss.SSS Z",
                Locale.US).format(new Date(timestamp));
    }

    private String reasonName(int reason) {
        switch (reason) {
            case android.app.ApplicationExitInfo.REASON_UNKNOWN: return "未知";
            case android.app.ApplicationExitInfo.REASON_EXIT_SELF: return "应用主动退出";
            case android.app.ApplicationExitInfo.REASON_SIGNALED: return "信号终止";
            case android.app.ApplicationExitInfo.REASON_LOW_MEMORY: return "系统内存不足";
            case android.app.ApplicationExitInfo.REASON_CRASH: return "Java 崩溃";
            case android.app.ApplicationExitInfo.REASON_CRASH_NATIVE: return "Native 原生崩溃";
            case android.app.ApplicationExitInfo.REASON_ANR: return "ANR 无响应";
            case android.app.ApplicationExitInfo.REASON_INITIALIZATION_FAILURE: return "初始化失败";
            case android.app.ApplicationExitInfo.REASON_PERMISSION_CHANGE: return "权限变化";
            case android.app.ApplicationExitInfo.REASON_EXCESSIVE_RESOURCE_USAGE: return "资源使用超限";
            case android.app.ApplicationExitInfo.REASON_USER_REQUESTED: return "用户请求退出";
            case android.app.ApplicationExitInfo.REASON_USER_STOPPED: return "用户停止应用";
            case android.app.ApplicationExitInfo.REASON_DEPENDENCY_DIED: return "依赖进程退出";
            case android.app.ApplicationExitInfo.REASON_OTHER: return "其他原因";
            default: return "其他/未知原因";
        }
    }

    private void saveCrashReport(Thread thread, Throwable throwable) {
        File temporary = null;
        try {
            File directory = new File(getFilesDir(), "crash_reports");
            if (!directory.exists() && !directory.mkdirs() && !directory.isDirectory()) {
                throw new java.io.IOException("Cannot create crash report directory: " + directory);
            }

            StringWriter stack = new StringWriter();
            throwable.printStackTrace(new PrintWriter(stack));
            String time = new SimpleDateFormat("yyyy-MM-dd HH:mm:ss.SSS Z",
                    Locale.US).format(new Date());

            String report = "M61207 Java 崩溃报告\n"
                    + "时间: " + time + "\n"
                    + "应用: " + getPackageName() + "\n"
                    + "版本: " + getAppVersion() + "\n"
                    + "设备: " + Build.MANUFACTURER + " " + Build.MODEL + "\n"
                    + "Android: " + Build.VERSION.RELEASE + " (SDK " + Build.VERSION.SDK_INT + ")\n"
                    + "进程 PID: " + Process.myPid() + "\n"
                    + "线程: " + thread.getName() + " (id=" + thread.getId() + ")\n"
                    + "异常: " + throwable.getClass().getName() + "\n"
                    + getRecentContext() + "\n"
                    + stack;

            File target = new File(directory, "latest-crash.txt");
            temporary = new File(directory, "latest-crash.tmp");
            try (FileOutputStream output = new FileOutputStream(temporary, false)) {
                output.write(report.getBytes(StandardCharsets.UTF_8));
                output.flush();
                output.getFD().sync();
            }
            if (!temporary.renameTo(target)) {
                try (FileOutputStream output = new FileOutputStream(target, false)) {
                    output.write(report.getBytes(StandardCharsets.UTF_8));
                    output.flush();
                    output.getFD().sync();
                }
                temporary.delete();
            }
            Log.e(TAG, "Saved uncaught exception report to " + target);
        } catch (Throwable loggingFailure) {
            if (temporary != null) temporary.delete();
            Log.e(TAG, "Failed to save uncaught exception report", loggingFailure);
            Log.e(TAG, "Original uncaught exception", throwable);
        }
    }

    private String getAppVersion() {
        try {
            android.content.pm.PackageInfo info =
                    getPackageManager().getPackageInfo(getPackageName(), 0);
            return info.versionName + " (" + info.versionCode + ")";
        } catch (Exception ignored) {
            return "未知";
        }
    }
}
