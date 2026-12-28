#!/usr/bin/env python3
"""Alternate two direct compilers on freshly generated Large BOOM events."""

import argparse
import hashlib
import json
import platform
import re
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / ".tools/cold"
DESIGN = ROOT / "cold/src/main/scala/Elaborate.scala"
CONFIG = ROOT / "cold/meta/large.json"
DCE = re.compile(
    rb"^\s*[\d.]+\s+\([^)]+%\)\s+([\d.]+)\s+\([^)]+%\)\s+(?:direct::)?IMDeadCodeElim$",
    re.MULTILINE,
)


def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def trial(chisel, compiler):
    with tempfile.TemporaryDirectory(prefix="fc-direct-") as temp:
        work = Path(temp)
        events = work / "tile.fcb"
        rtl = work / "rtl"
        rtl.mkdir()
        subprocess.run(
            [chisel, "--hybrid", ROOT / ".tools/upstream", DESIGN, CONFIG, work / "negotiation.json", events],
            cwd=work,
            check=True,
        )
        start = time.monotonic_ns()
        result = subprocess.run([compiler, events, "fast", "--timing"], cwd=rtl, check=True, capture_output=True)
        wall = (time.monotonic_ns() - start) / 1e6
        times = DCE.findall(result.stderr)
        if len(times) != 1:
            raise SystemExit(f"Expected one CIRCT dead code elimination timing for {compiler}")
        sample = dict(wall_ms=wall, **json.loads(result.stdout), imdead_ms=round(float(times[0]) * 1000, 4))
        hashes = {file.name: digest(file) for file in sorted(rtl.iterdir()) if file.is_file()}
        if "BoomTile.sv" not in hashes or "filelist.f" not in hashes:
            raise SystemExit(f"{compiler} emitted incomplete BOOM output")
        identity = dict(
            events_sha256=digest(events),
            files=len(hashes),
            rtl_sha256=hashlib.sha256(json.dumps(hashes).encode()).hexdigest(),
        )
        return sample, identity


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True, help="Previously built reference direct executable")
    parser.add_argument("--baseline-commit", required=True)
    parser.add_argument("--direct", type=Path, default=TOOLS / "direct")
    parser.add_argument("--chisel", type=Path, default=TOOLS / "chisel")
    parser.add_argument("--pairs", type=int, default=8)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.pairs < 1:
        parser.error("--pairs must be positive")
    tools = dict(baseline=args.baseline.resolve(), direct=args.direct.resolve())
    chisel = args.chisel.resolve()
    programs = dict(chisel=chisel, **tools)
    hashes = {key: digest(tool) for key, tool in programs.items()}
    samples = []
    expected = None
    for pair in range(1, args.pairs + 1):
        for name in (list(tools) if pair % 2 else reversed(tools)):
            values, identity = trial(chisel, tools[name])
            if expected is None:
                expected = identity
            if expected != identity:
                raise SystemExit(f"Input or output changed for {name} in pair {pair}")
            samples.append(dict(tool=name, pair=pair, **values))
            print(name, pair, values, flush=True)
    for name, tool in programs.items():
        if digest(tool) != hashes[name]:
            raise SystemExit(f"{tool} changed during the comparison")
    medians = {
        name: {
            phase: statistics.median(row[phase] for row in samples if row["tool"] == name)
            for phase in ("wall_ms", "mlir_ms", "passes_ms", "imdead_ms")
        }
        for name in tools
    }
    report = dict(
        name="boom",
        design=f"WithNLargeBooms(64), BOOM v4 tile from {DESIGN.relative_to(ROOT)}",
        scope="Prepared direct CIRCT fast backend. Each process reads fresh native events. "
        "Timing excludes frontend compilation, generation, system assembly, linked verification and Lean.",
        method="cold/direct/bench.py alternates the reference and candidate each pair. "
        "Both run fast --timing and write a fresh output directory. "
        "Each events digest and the complete sorted filename to SHA256 map must match.",
        phases={
            "wall_ms": "Direct process from launch to exit, including timing output",
            "mlir_ms": "Read events, construct FIRRTL dialect operations and verify initial MLIR",
            "passes_ms": "Run the CIRCT pipeline through split SystemVerilog export",
            "imdead_ms": "Intermodule dead code elimination within passes_ms, from the MLIR wall timer",
        },
        host=platform.platform(),
        design_sources={str(file.relative_to(ROOT)): digest(file) for file in (DESIGN, CONFIG)},
        baseline_commit=args.baseline_commit,
        direct_sources={
            file.name: digest(file)
            for file in sorted(Path(__file__).parent.iterdir())
            if file.suffix in (".h", ".cpp", ".sh", ".py")
        },
        sdk_sha256=(ROOT / ".tools/direct/.sdk-sha256").read_text().strip(),
        builders=hashes,
        samples=samples,
        identity=expected,
        medians=medians,
    )
    args.out.write_text(json.dumps(report, indent=2) + "\n")
    print(medians)


if __name__ == "__main__":
    main()
