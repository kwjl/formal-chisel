#!/usr/bin/env python3
"""Time end-to-end CLI invocations with fresh caches, cache hits and changed hart counts."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("design", choices=["native", "boom", "harness"])
parser.add_argument("--cold", type=int, default=3)
parser.add_argument("--warm", type=int, default=7)
parser.add_argument("--cores", type=int, default=64)
parser.add_argument("--rob", type=int, default=256)
parser.add_argument("--issue", type=int, default=8)
parser.add_argument("--json", type=Path)
args = parser.parse_args()
if min(args.cold, args.warm) < 1 or not 2 <= args.cores <= 1024:
    parser.error("positive sample counts and 2..1024 cores required")
fc = Path("target/release/fc")
samples = {"cold": [], "unchanged": []}
if args.design != "harness":
    samples.update({"changed_hart_count": [], "unchanged_with_lean": []})


def invoke(root, count, group):
    dest = root / "out"
    if args.design == "harness":
        cmd = [fc, "lower", "build/inputs/LargeBoomV4Config.fir", "--chipyard", "--out", dest]
    else:
        cmd = [fc, "boom" if args.design == "boom" else "build", "--out", dest,
               "--cache", root / "cache", "--cores", str(count)]
        if args.design == "native":
            cmd += ["--rob", str(args.rob), "--issue", str(args.issue)]
        if group == "unchanged_with_lean":
            cmd += ["--verify"]
    start = time.perf_counter_ns()
    run = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    elapsed = (time.perf_counter_ns() - start) / 1_000_000
    if run.returncode:
        raise SystemExit(run.stderr)
    if ("cache hit" in run.stderr) != (group != "cold"):
        raise SystemExit(f"unexpected compile state for {group}: {run.stderr}")
    samples[group].append(elapsed)
    artifact = Path(run.stdout.strip())
    if args.design == "harness":
        artifact /= "BoomCore.sv"
    # Confirm identical contents separately from the timed process. The CLI
    # already verifies every file in a cache entry on every hit.
    return hashlib.sha256(artifact.read_bytes()).hexdigest()


with tempfile.TemporaryDirectory(prefix="fc-bench-") as tmp:
    for index in range(args.cold):
        root = Path(tmp) / str(index)
        digest = invoke(root, args.cores, "cold")
    for _ in range(args.warm):
        if invoke(root, args.cores, "unchanged") != digest:
            raise SystemExit("unchanged build produced different RTL")
    if args.design != "harness":
        for _ in range(min(3, args.warm)):
            if invoke(root, args.cores, "unchanged_with_lean") != digest:
                raise SystemExit("Lean check changed RTL")
        for index in range(args.warm):
            count = args.cores if index % 2 else args.cores // 2
            same = invoke(root, count, "changed_hart_count") == digest
            if same != (count == args.cores):
                raise SystemExit("unexpected hart-count change result")

medians = {k: statistics.median(v) for k, v in samples.items()}
report = {
    "design": args.design, "machine": platform.platform(),
    "cores": None if args.design == "harness" else args.cores,
    "rob": args.rob if args.design == "native" else None,
    "issue": args.issue if args.design == "native" else None,
    "timing": "wall, process launch through exit, milliseconds",
    "samples_ms": samples, "median_ms": medians,
    "cold_over_unchanged": medians["cold"] / medians["unchanged"],
}
print(json.dumps(report, indent=2))
if args.json:
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(report, indent=2) + "\n")
