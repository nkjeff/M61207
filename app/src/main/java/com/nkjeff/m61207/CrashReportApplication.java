package com.nkjeff.m61207;

import android.app.Application;
import android.content.Context;
import android.os.Build;
import android.os.Process;
import android.util.Log;

import java.io.File;
import java.io.FileOutputStream;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.Date;
import java.util.Locale;

public final class CrashReportApplication extends Application {
    private static final String TAG = "M61207-CrashReport";
    private Thread.UncaughtExceptionHandler previousHandler;

    @Override
    protected void attachBaseContext(Context base) {
        super.attachBaseContext(base);
        installCrashHandler();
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
                    + "设备: " + Build.MANUFACTURER + " " + Build.MODEL + "\n"
                    + "Android: " + Build.VERSION.RELEASE + " (SDK " + Build.VERSION.SDK_INT + ")\n"
                    + "进程 PID: " + Process.myPid() + "\n"
                    + "线程: " + thread.getName() + " (id=" + thread.getId() + ")\n"
                    + "异常: " + throwable.getClass().getName() + "\n\n"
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
}
