"""Measure fresh build process groups without counting the benchmark driver."""

import ctypes
import os
import platform
import signal
import statistics
import subprocess
import sys
import threading
import time
from pathlib import Path

INTERVAL = 0.02
TARGETS = {"wall_seconds": 100, "cpu_seconds": 10, "peak_rss_bytes": 10}


class DarwinGroup:
    """libproc PROC_PGRP_ONLY and rusage_info_v0, both from the macOS SDK."""

    def __init__(self, pid):
        self.group = pid
        self.lib = ctypes.CDLL("/usr/lib/libproc.dylib")
        self.pids = (ctypes.c_int * 128)()
        # 16-byte UUID followed by ten uint64_t fields.
        self.usage = (ctypes.c_uint64 * 12)()
        self.name = ctypes.create_string_buffer(64)

    def sample(self):
        while True:
            size = ctypes.sizeof(self.pids)
            count = self.lib.proc_listpids(2, self.group, self.pids, size)
            if count < 0:
                raise RuntimeError("cannot enumerate the build process group")
            if count < size:
                break
            self.pids = (ctypes.c_int * (len(self.pids) * 2))()
        for pid in self.pids[: count // ctypes.sizeof(ctypes.c_int)]:
            if pid <= 0 or self.lib.proc_pid_rusage(pid, 0, self.usage):
                continue  # process exited between listing and sampling
            n = self.lib.proc_name(pid, self.name, len(self.name))
            name = self.name.value.decode(errors="replace") if n > 0 else "exiting"
            yield name, self.usage[8], self.usage[9]


class LinuxGroup:
    def __init__(self, pid):
        self.group = str(pid)
        self.pagesize = os.sysconf("SC_PAGE_SIZE")

    def sample(self):
        with os.scandir("/proc") as entries:
            for item in entries:
                if not item.name.isdigit():
                    continue
                try:
                    stat = (Path(item.path) / "stat").read_text(errors="replace")
                except (FileNotFoundError, PermissionError, ProcessLookupError):
                    continue
                # Field 2 (comm) may contain whitespace and parentheses.
                name, fields = stat.rsplit(")", 1)
                fields = fields.split()
                if fields[2] == self.group:  # fields 5 (pgrp) and 24 (rss)
                    yield name.split("(", 1)[1], int(fields[21]) * self.pagesize, 0


def measure(command, **options):
    """Return elapsed time, waited CPU and sampled concurrent memory.

    The worker starts a fresh process group. wait4 accounts child CPU through
    the worker's own waits, including processes shorter than a sampling tick.
    The sampler and its kernel queries run outside the group.
    """
    factory = {"darwin": DarwinGroup, "linux": LinuxGroup}.get(sys.platform)
    if factory is None:
        raise RuntimeError("build resource accounting needs Darwin or Linux")
    stop = threading.Event()
    peak = samples = footprint = 0
    resident_time = 0.0
    at_peak = {}
    failed = []
    start = time.perf_counter()
    proc = subprocess.Popen(command, start_new_session=True, **options)

    def monitor():
        nonlocal peak, samples, at_peak, footprint, resident_time
        try:
            group = factory(proc.pid)
            last = start
            while not stop.is_set():
                names = {}
                private = 0
                for name, rss, charge in group.sample():
                    names[name] = names.get(name, 0) + rss
                    private += charge
                now = time.perf_counter()
                if names:
                    total = sum(names.values())
                    samples += 1
                    resident_time += total * (now - last)
                    footprint = max(footprint, private)
                    if total > peak:
                        peak, at_peak = total, names
                last = now
                stop.wait(INTERVAL)
        except Exception as exc:
            failed.append(exc)

    sampler = threading.Thread(target=monitor)
    sampler.start()
    try:
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter() - start
    except BaseException:
        try:
            os.killpg(proc.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        proc.wait()
        raise
    finally:
        stop.set()
        sampler.join()
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, command)
    if failed:
        raise failed[0]
    if not peak or samples < 2:
        raise RuntimeError("too few memory samples to report build efficiency")
    cpu = usage.ru_utime + usage.ru_stime
    result = dict(
        wall_seconds=elapsed,
        user_seconds=usage.ru_utime,
        system_seconds=usage.ru_stime,
        cpu_seconds=cpu,
        mean_cores=cpu / elapsed,
        peak_rss_bytes=peak,
        rss_bytes_at_peak_by_executable=at_peak,
        rss_byte_seconds=resident_time,
        samples=samples,
    )
    if sys.platform == "darwin":
        result["peak_footprint_bytes"] = footprint
    return result


def summarize(samples):
    metrics = [k for k in samples["native"][0] if k not in ("samples", "rss_bytes_at_peak_by_executable")]
    medians = {
        mode: {k: statistics.median(run[k] for run in data) for k in metrics}
        for mode, data in samples.items()
    }
    goals = {}
    for k, factor in TARGETS.items():
        baseline = medians["scala"][k]
        native = medians["native"][k]
        goals[k] = {
            "target_factor": factor,
            "target_max": baseline / factor,
            "scala_over_native": baseline / native,
            "met": native <= baseline / factor,
        }
    return dict(
        host=platform.platform(),
        logical_cpus=os.cpu_count(),
        sample_interval_seconds=INTERVAL,
        method=(
            "wait4 user + system CPU seconds of each worker and waited descendants. "
            "Peak RSS is the largest simultaneous sum over that worker's process group. "
            "Shared mappings may count repeatedly. Sampling can miss short peaks. "
            "RSS byte-seconds are estimated from consecutive samples. "
            "On Darwin also report the peak summed physical footprint."
        ),
        runs=samples,
        medians=medians,
        goals=goals,
    )
