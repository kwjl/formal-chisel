#!/usr/bin/env python3
"""Alternating native frontend or direct backend timings, separate from the end-to-end benchmark."""

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from statistics import median

from bench import ROOT, TOOLS, check_tools, native_digest, versions


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def measure(builder, frontend):
    with tempfile.TemporaryDirectory(prefix="fc-backend-") as tmp:
        work = Path(tmp)
        events = work / "Tile.fcb"
        negotiation = work / "negotiation.json"
        start = time.monotonic_ns()
        subprocess.run(
            [
                builder if frontend else TOOLS / "cold/chisel",
                "--hybrid",
                TOOLS / "upstream",
                ROOT / "cold/src/main/scala/Elaborate.scala",
                ROOT / "cold/meta/large.json",
                negotiation,
                events,
            ],
            cwd=work,
            check=True,
        )
        if frontend:
            wall_ms = (time.monotonic_ns() - start) / 1e6
            identity = {
                "event_bytes": events.stat().st_size,
                "event_sha256": digest(events),
                "negotiation_sha256": digest(negotiation),
            }
            return identity, {"wall_ms": wall_ms}
        rtl = work / "rtl"
        rtl.mkdir()
        start = time.monotonic_ns()
        result = subprocess.run([builder, events, "fast"], cwd=rtl, capture_output=True, check=False)
        wall_ms = (time.monotonic_ns() - start) / 1e6
        if result.returncode:
            raise SystemExit(result.stderr.decode())
        files = {str(p.relative_to(rtl)): digest(p) for p in sorted(rtl.rglob("*")) if p.is_file()}
        if "BoomTile.sv" not in files:
            raise SystemExit("Missing tile output")
        identity = {
            "event_bytes": events.stat().st_size,
            "event_sha256": digest(events),
            "files": len(files),
            "files_sha256": hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest(),
        }
        return identity, dict(wall_ms=wall_ms, **json.loads(result.stdout))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--frontend", action="store_true", help="compare chisel executables instead of direct"
    )
    parser.add_argument("--baseline", required=True, type=Path, help="path to previous executable")
    parser.add_argument("--revision", required=True, help="source revision used for the baseline")
    parser.add_argument("--pairs", type=int, default=4)
    parser.add_argument("--json", required=True, type=Path)
    args = parser.parse_args()
    if args.pairs <= 0 or args.pairs % 2:
        parser.error("choose an even number of pairs so both orders occur equally often")
    check_tools()
    if args.frontend:
        binary = "chisel"
        fields = ("wall_ms",)
        method = (
            "Native frontend process time from extracted Scala sources through negotiation and event export. "
            "Fresh Large BOOM compilation and elaboration each sample. Alternating order, no warmup. "
            "Excludes extraction, CIRCT, Lean and cluster link. Event and negotiation digests checked outside timing."
        )
    else:
        binary = "direct"
        fields = ("wall_ms", "mlir_ms", "passes_ms", "shared_modules")
        method = (
            "Only direct fast CIRCT process time. Fresh native Large BOOM elaboration before "
            "every sample. Alternating order, no warmup. Excludes generator, Lean and cluster link. "
            "All event streams and all split output files checked outside timing."
        )
    builders = {"previous": args.baseline.resolve(), "current": TOOLS / "cold" / binary}
    fingerprint = native_digest(True)
    executables = {case: digest(path) for case, path in builders.items()}
    samples = []
    reference = None
    for i in range(args.pairs):
        for case in reversed(builders) if i % 2 else builders:
            identity, metrics = measure(builders[case], args.frontend)
            print(f"Pair {i + 1} {case} {metrics['wall_ms']:.1f} ms", file=sys.stderr)
            if reference is None:
                reference = identity
            if identity != reference:
                raise SystemExit(f"Events or output files differ for {case} in pair {i + 1}")
            samples.append(dict(case=case, **metrics))
    if native_digest(True) != fingerprint or any(digest(p) != executables[k] for k, p in builders.items()):
        raise SystemExit("Compiler or generator changed during measurement")
    medians = {
        case: {key: median(s[key] for s in samples if s["case"] == case) for key in fields}
        for case in builders
    }
    report = {
        "method": method,
        "baseline_revision": args.revision,
        "tools": versions(reference=False),
        "executables_sha256": executables,
        "inputs_sha256": fingerprint,
        "identical": reference,
        "samples": samples,
        "medians": medians,
        "speedup": medians["previous"]["wall_ms"] / medians["current"]["wall_ms"],
    }
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    main()
