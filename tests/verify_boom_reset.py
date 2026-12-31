"""Qualify the physical SRAM pair and its complete logical feedback transition."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile

from boom_power_boot import ROOT, original_exports
from native_hw import hw_equiv, lean
import boom_equiv
from boom_reset import DIGESTS, LOGICAL, read_split, transform_split
import boom_sram_proof
import state_layout


def prepare(tile):
    """Start with one original export per backend. The byte checks must
    succeed before either logical replacement is used for translation."""
    src = read_split(tile)
    return transform_split(src), transform_split(src, logical=True)


def translate(tile, kind, logical):
    for filename, data in logical.items():
        (tile / filename).write_bytes(data)
    return hw_equiv._translate(tile, "BoomTile", kind, layout=True)


def check_tile(out, filename, code, **options):
    if filename == "BoomFullTrace.lean":
        code = "import BoomSRAM\n" + code + (ROOT / "formal/BoomSRAMTrace.lean.in").read_text()
    lean(out, filename, code, **options)


def prove(native, reference, out):
    out.mkdir(parents=True, exist_ok=True)
    audit = out / "BoomFullTrace.json"
    audit.unlink(missing_ok=True)
    tiles = {"hw": native, "firrtl": reference}
    images = {kind: prepare(tile) for kind, tile in tiles.items()}
    boom_sram_proof.certify(out, lean, images)
    print("PASS physical SRAM replacement in both tile hierarchies", flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(translate, tile, kind, images[kind][1]) for kind, tile in tiles.items()]
        (a, hw, left), (b, firrtl, right) = [job.result() for job in jobs]
    if {"hw": left, "firrtl": right} != LOGICAL:
        raise ValueError("unexpected logical BOOM pair")
    mapping = state_layout.plan(a, b)
    lean(out, "StateLayout.lean", state_layout.proof(mapping, LOGICAL), module=True, export=False)
    boom_equiv.prove_outputs(a, hw, b, firrtl, LOGICAL, out, check_tile, deterministic=True)
    record_sram(audit, images)


def record_sram(audit, images):
    report = json.loads(audit.read_text())
    if report["digests"] != LOGICAL or report["open_reads"] or report["reset"] != "independentPowerUp":
        raise ValueError("missing closed logical reset theorem")
    report.update(physical_digests=DIGESTS, sram_theorem="independentSRAM",
                  sram_import_assumptions={
                      "hwImport": "One native edge preserves pins and encoded logical successor",
                      "firrtlImport": "One FIRRTL edge preserves pins and encoded logical successor"},
                  sram_modules={k: [name for name in p if p[name] != l[name]]
                                for k, (p, l) in images.items()})
    audit.write_text(json.dumps(report, indent=2) + "\n")
    print("PASS SRAM normalization and independentPowerUp for all reset-starting finite traces")
    print("PASS independentSRAM given the two one-edge frontend bindings", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", type=Path, default=ROOT / "build/native-hw/sram")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        prove(*original_exports(tmp), args.proofs)
