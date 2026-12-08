package com.nkjeff.m61207;

import android.app.Application;
import android.os.Build;
import android.os.Process;

import java.io.File;
import java.io.FileOutputStream;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.Date;
import java.util.Locale;

public final class CrashReportApplication extends Application {
    private Thread.UncaughtExceptionHandler previousHandler;

    @Override
    public void onCreate() {
        super.onCreate();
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
    }

    private void saveCrashReport(Thread thread, Throwable throwable) {
        try {
            File directory = new File(getFilesDir(), "crash_reports");
            if (!directory.exists() && !directory.mkdirs()) return;

            StringWriter stack = new StringWriter();
            throwable.printStackTrace(new PrintWriter(stack));
            String time = new SimpleDateFormat("yyyy-MM-dd HH:mm:ss.SSS Z",
                    Locale.US).format(new Date());

            String report = "M61207 Java 崩溃报告\n"
                    + "时间: " + time + "\n"
                    + "应用: " + getPackageName() + "\n"
                    + "设备: " + Build.MANUFACTURER + " " + Build.MODEL + "\n"
                    + "Android: " + Build.VERSION.RELEASE + " (SDK " + Build.VERSION.SDK_INT + ")\n"
                    + "线程: " + thread.getName() + " (id=" + thread.getId() + ")\n"
                    + "异常: " + throwable.getClass().getName() + "\n\n"
                    + stack;

            File target = new File(directory, "latest-crash.txt");
            File temporary = new File(directory, "latest-crash.tmp");
            try (FileOutputStream output = new FileOutputStream(temporary, false)) {
                output.write(report.getBytes(StandardCharsets.UTF_8));
                output.flush();
                output.getFD().sync();
            }
            if (target.exists() && !target.delete()) return;
            if (!temporary.renameTo(target)) {
                try (FileOutputStream output = new FileOutputStream(target, false)) {
                    output.write(report.getBytes(StandardCharsets.UTF_8));
                    output.flush();
                    output.getFD().sync();
                }
                temporary.delete();
            }
        } catch (Throwable ignored) {
            // Preserve the original crash; diagnostic logging must never mask it.
        }
    }
}
