"""Resource comparisons must cover the worker's subprocesses and use matched medians."""

import subprocess
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
from build_usage import measure, summarize


class BuildUsage(unittest.TestCase):
    def test_descendants(self):
        # Touch every page. Leave the worker idle while the grandchild burns CPU.
        leaf = """
import time
data = b'x' * (24 * 1024 * 1024)
end = time.process_time() + .15
while time.process_time() < end:
    pass
"""
        wrapper = "import subprocess, sys; subprocess.run([sys.executable, '-c', sys.argv[1]], check=True)"
        sample = measure([sys.executable, "-c", wrapper, leaf])
        self.assertGreaterEqual(sample["cpu_seconds"], .14)
        self.assertGreater(sample["peak_rss_bytes"], 24 * 1024 * 1024)
        self.assertEqual(sample["peak_rss_bytes"], sum(sample["rss_bytes_at_peak_by_executable"].values()))
        self.assertAlmostEqual(sample["cpu_seconds"], sample["user_seconds"] + sample["system_seconds"])
        self.assertAlmostEqual(sample["mean_cores"], sample["cpu_seconds"] / sample["wall_seconds"])
        self.assertGreater(sample["rss_byte_seconds"], 0)

    def test_worker_failure(self):
        with self.assertRaises(subprocess.CalledProcessError):
            measure([sys.executable, "-c", "raise SystemExit(7)"])

    def test_goals_compare_cold_medians(self):
        def runs(scale):
            return [dict(wall_seconds=x, cpu_seconds=scale * x, peak_rss_bytes=5 * x)
                    for x in (1, 2, 1200)]

        native = runs(1)
        scala = [{k: v * 10 for k, v in sample.items()} for sample in runs(.5)]
        report = summarize(dict(native=native, scala=scala, reuse=runs(.001)))
        goals = report["goals"]
        self.assertEqual(report["medians"]["native"]["cpu_seconds"], 2)
        self.assertEqual(goals["cpu_seconds"]["scala_over_native"], 5)
        self.assertFalse(goals["cpu_seconds"]["met"])
        self.assertTrue(goals["peak_rss_bytes"]["met"])
        self.assertEqual(goals["wall_seconds"]["target_max"], .2)
        self.assertFalse(goals["wall_seconds"]["met"])


if __name__ == "__main__":
    unittest.main()
