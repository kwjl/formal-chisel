"""Isolate the effect of grouping CIRCT observation wrappers on one verified tile."""

import argparse
import hashlib
import json
import resource
import statistics
import subprocess
import sys
import time
from pathlib import Path
from unittest.mock import patch

import fabric_proof as fp

# Keep the submission order of fabric_proof.cache_certificates.
MODES = ("separate", "grouped", "split")
VIEWS = (
    "LoadLSU", "Load", "ProbeBase", "Data", "Permission", "HazardBits",
    "TagBits", "Replay", "LoadMiss", "Refill", "ReplyBits", "ReplyA",
)


def sample(product, mode):
    manifest = json.loads((product / "manifest.json").read_text())["sha256"]
    groups = json.loads((fp.FORMAL / "modules.json").read_text())
    bindings = {name: groups[name] for name in VIEWS}
    batch = fp.batch_proofs
    extract = fp.extract
    roots = []

    def arrange(*args, **kwargs):
        if mode == "separate":
            kwargs.pop("probe_roots")
        elif mode == "grouped":
            # Reconstruct the earlier configuration without changing
            # contracts, bindings, submission order or the toolchain.
            kwargs["probe_roots"] = kwargs["probe_roots"] | {"TagLSU"}
        return batch(*args, **kwargs)

    def count(sv, top, *args, **kwargs):
        roots.append(top)
        return extract(sv, top, *args, **kwargs)

    with patch.object(fp, "batch_proofs", arrange), patch.object(fp, "extract", count):
        wall = time.monotonic()
        cpu = time.process_time()
        proofs = fp.private_batch(product, bindings, mixed=False)
        cpu = time.process_time() - cpu
        wall = time.monotonic() - wall
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    for name, text in proofs.items():
        raw = (product / name).read_bytes()
        if text.encode() != raw or hashlib.sha256(raw).hexdigest() != manifest[name]:
            raise ValueError(f"proof mismatch in {name}")
    if len(proofs) != 17:
        raise ValueError("unexpected BOOM proof set")
    return {
        "mode": mode, "wall_seconds": wall, "cpu_seconds": cpu,
        "peak_rss_bytes": rss if sys.platform == "darwin" else rss * 1024,
        "imports": len(roots), "roots": sorted(roots), "files": sorted(proofs),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product", type=Path, default=fp.FORMAL.parent / "build/products/boom64")
    parser.add_argument("--worker", choices=MODES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        print(json.dumps(sample(args.product, args.worker)))
        return
    raw = (args.product / "BoomTile.sv").read_bytes()
    tile = hashlib.sha256(raw).hexdigest()
    if tile != json.loads((args.product / "manifest.json").read_text())["sha256"]["BoomTile.sv"]:
        raise ValueError("tile disagrees with product manifest")
    runs = []
    for mode in (*MODES, *reversed(MODES)):
        buf = subprocess.check_output(
            [sys.executable, __file__, "--product", args.product, "--worker", mode]
        )
        row = json.loads(buf)
        if runs and row["files"] != runs[0]["files"]:
            raise ValueError("proof sets differ")
        runs.append(row)
    medians = {
        mode: {
            key: statistics.median(r[key] for r in runs if r["mode"] == mode)
            for key in ("wall_seconds", "cpu_seconds", "peak_rss_bytes", "imports")
        }
        for mode in MODES
    }
    print(json.dumps({
        "scope": "Private cache CIRCT import only. Fresh process per trial, one fixed tile, "
                 "four workers, byte comparison with the product after timing.",
        "tile_sha256": tile, "medians": medians, "runs": runs,
    }, indent=2))


if __name__ == "__main__":
    main()
