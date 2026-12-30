"""Compare whole-unit and module-closure imports against a verified native BOOM product."""

import argparse
import hashlib
import json
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import time
from unittest.mock import patch

import buffers_proof
import build
import comb_proof
import fabric_proof
import native_system


def sample(product, mode):
    manifest = json.loads((product / "manifest.json").read_text())
    if (manifest["core"], manifest["harts"]) != ("boom", 64) or not fabric_proof.native_boom(product):
        raise ValueError("expected a native 64-hart Large BOOM product")
    if comb_proof._translate() is None:
        raise ValueError("in-process CIRCT translator required for process CPU accounting")
    roots = []

    def extract(sv, top, *args, **kwargs):
        if kwargs.get("module_closure"):
            roots.append(top)
            kwargs["module_closure"] = mode == "closure"
        return comb_proof.extract(sv, top, *args, **kwargs)

    with (patch.object(fabric_proof, "extract", extract),
          patch.object(buffers_proof, "extract", extract)):
        start, cpu = time.monotonic(), time.process_time()
        proofs = fabric_proof.cache_certificates(product)
        elapsed, cpu = time.monotonic() - start, time.process_time() - cpu
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if len(proofs) != 47 or not roots:
        raise ValueError("missing native cache projections")

    proofs.update(fabric_proof.certificates(product))
    proofs["Platform.lean"] = native_system.certificate(product, ["boom"] * 64)
    if len(proofs) != 67 or sorted(proofs) != sorted(manifest["lean"]):
        raise ValueError("expected the full BOOM proof set")
    modern = (product / "Platform.lean").read_bytes().startswith(b"module\n")
    for name, text in proofs.items():
        if modern:
            text = build.module_source(text)
        raw = (product / name).read_bytes()
        if text.encode() != raw or hashlib.sha256(raw).hexdigest() != manifest["sha256"][name]:
            raise ValueError(f"regenerated proof mismatch in {name}")
    return {
        "mode": mode, "wall_seconds": elapsed, "cpu_seconds": cpu,
        "peak_rss_bytes": rss if sys.platform == "darwin" else rss * 1024,
        "roots": sorted(roots), "matched_sources": len(proofs),
    }


def main():
    modes = ("whole", "closure")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product", type=Path,
                        default=build.ROOT / "build/products/boom64-hw-only")
    parser.add_argument("--worker", choices=modes, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        print(json.dumps(sample(args.product, args.worker)))
        return
    manifest = json.loads((args.product / "manifest.json").read_text())
    for name in manifest["rtl"]:
        with (args.product / name).open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != manifest["sha256"][name]:
                raise ValueError(f"RTL mismatch in {name}")
    runs = []
    for mode in (*modes, *reversed(modes), *modes):
        row = json.loads(subprocess.check_output(
            [sys.executable, __file__, "--product", args.product, "--worker", mode]))
        if runs and row["roots"] != runs[0]["roots"]:
            raise ValueError("import roots changed between runs")
        runs.append(row)
    medians = {mode: {k: statistics.median(r[k] for r in runs if r["mode"] == mode)
                       for k in ("wall_seconds", "cpu_seconds", "peak_rss_bytes")} for mode in modes}
    print(json.dumps({
        "scope": "47 cache sources, fresh process per trial. All 67 regenerated sources checked "
                 "against the product after timing. Excludes Lean compilation and linked RTL import.",
        "tile_sha256": manifest["sha256"]["BoomTile.sv"], "medians": medians, "runs": runs,
    }, indent=2))


if __name__ == "__main__":
    main()
