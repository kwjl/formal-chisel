"""Measure Lean code generation on fixed BOOM-64 views, outside the cold comparison."""

import argparse
import hashlib
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from native_system import BOOM_PROOFS, CACHE_PROOFS, FABRIC_PROOFS

root = Path(__file__).resolve().parents[2]
lean = root / ".tools/lean/bin/lean"
modules = ("Directory", "Ingress", "Permission", "ReplyA", "ReplyBits", "Refill")
deps = ("Data", "Slot", "HazardBits")
flags = ["-DwarningAsError=true", "-Dcompiler.extract_closed=false", "-DElab.async=false"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(name, src, out, imports):
    code = src / (name + ".lean")
    obj = out / (name + ".olean")
    start = time.monotonic()
    with subprocess.Popen(
        [lean, *flags, f"--root={src}", "-o", obj, code],
        env=dict(os.environ, LEAN_PATH=str(imports), LEAN_NUM_THREADS="1"),
    ) as proc:
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        if proc.returncode:
            raise RuntimeError(f"Lean failed on {name}")
    return {
        "wall_seconds": time.monotonic() - start,
        "cpu_seconds": usage.ru_utime + usage.ru_stime,
        "olean_bytes": obj.stat().st_size,
        "peak_rss_bytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
    }


def run(version, path, tmp):
    with tempfile.TemporaryDirectory() as work:
        parts = {name: check(name, path, Path(work), tmp) for name in modules}
    totals = {
        key: (max if key == "peak_rss_bytes" else sum)(v[key] for v in parts.values())
        for key in parts[modules[0]]
    }
    print(version, totals, flush=True)
    return {"version": version, "modules": parts, "totals": totals}


def normalized(path):
    return path.read_text().replace("noncomputable def ", "def ").replace("noncomputable section\n", "")


def check_sources(before, after):
    files = {p.name for p in after.glob("*.lean")}
    expected = set(BOOM_PROOFS) | set(CACHE_PROOFS) | set(FABRIC_PROOFS) | {"Platform.lean"}
    if files != {p.name for p in before.glob("*.lean")} or files != expected:
        raise ValueError("Both BOOM-64 products must have the same 67 Lean sources")
    for name in sorted(files):
        if normalized(before / name) != normalized(after / name):
            raise ValueError(f"{name} differs beyond noncomputable markers")
    for name in deps:
        filename = name + ".lean"
        if digest(before / filename) != digest(after / filename):
            raise ValueError(f"Shared import {filename} differs between revisions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True, help="old generated BOOM-64 product")
    parser.add_argument("--label", default="baseline")
    parser.add_argument("--current", type=Path, default=root / "build/products/boom64")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.label == "current" or args.baseline.resolve() == args.current.resolve():
        parser.error("choose a distinct baseline and label")
    products = {args.label: args.baseline.resolve(), "current": args.current.resolve()}
    before, after = products.values()
    check_sources(before, after)
    report = {
        "scope": "Six fixed proof modules checked serially. Three matching imports compiled once outside timers. "
        "All 67 product proofs match after stripping noncomputable modifiers. "
        "Maximum process RSS from wait4, total CPU, wall and .olean sizes per pass.",
        "lean": subprocess.check_output([lean, "--version"], text=True).strip(),
        "host": platform.platform(),
        "lean_num_threads": 1,
        "options": flags,
        "hashes": {
            version: {n: digest(p / (n + ".lean")) for n in modules + deps} for version, p in products.items()
        },
    }
    with tempfile.TemporaryDirectory() as tmp:
        for name in deps:
            check(name, after, Path(tmp), tmp)
        runs = [run(v, products[v], tmp) for v in (args.label, "current", "current", args.label)]
    report["runs"] = runs
    report["medians"] = {
        v: {
            k: statistics.median(a["totals"][k] for a in runs if a["version"] == v) for k in runs[0]["totals"]
        }
        for v in products
    }
    args.out.parent.mkdir(exist_ok=True, parents=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
