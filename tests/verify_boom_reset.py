"""Qualify both SRAM hierarchies with the actual instance command cones."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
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


def translate(tile, kind, logical, out):
    for filename, data in logical.items():
        (tile / filename).write_bytes(data)
    return hw_equiv._translate(tile, "BoomTile", kind, layout=True, memory_inputs=True, certificate=out)


def check_tile(out, filename, code, **options):
    if filename != "BoomFullTrace.lean":
        return lean(out, filename, code, **options)
    options["export"] = True
    lean(out, filename, "import BoomSRAMController\n" + code, **options)
    # Use a separately maintained statement. Adding a premise in the
    # generator must fail this independent consumer of the exported proof.
    compiler = os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean"
    subprocess.run([compiler, "-DwarningAsError=true", ROOT / "formal/BoomSRAMAudit.lean"],
                   env=dict(os.environ, LEAN_PATH=str(out.resolve()), LEAN_ABORT_ON_PANIC="1"),
                   check=True)


def prove(native, reference, out):
    out.mkdir(parents=True, exist_ok=True)
    audit = out / "BoomFullTrace.json"
    audit.unlink(missing_ok=True)
    tiles = {"hw": native, "firrtl": reference}
    images = {kind: prepare(tile) for kind, tile in tiles.items()}
    boom_sram_proof.certify(out, lean, images)
    lean(out, "BoomSRAMController.lean", (ROOT / "formal/BoomSRAMController.lean").read_text(), module=True)
    print("PASS physical SRAM replacement in both tile hierarchies", flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(translate, tile, kind, images[kind][1], out) for kind, tile in tiles.items()]
        (a, hw, left), (b, firrtl, right) = [job.result() for job in jobs]
    if {"hw": left, "firrtl": right} != LOGICAL:
        raise ValueError("unexpected logical BOOM pair")
    mapping = state_layout.plan(a, b)
    lean(out, "StateLayout.lean", state_layout.proof(mapping, LOGICAL), module=True, export=False)
    boom_equiv.prove_outputs(a, hw, b, firrtl, LOGICAL, out, check_tile, deterministic=True,
                             controllers=[images[k][1] for k in tiles])
    record_sram(audit, images)


def record_sram(audit, images):
    report = json.loads(audit.read_text())
    feedback = set(report["initial_fields"]).union(*report["tail_updates"].values())
    arrays = {name for name in feedback if name.endswith(".Memory")}
    if (report["digests"] != LOGICAL or report["open_reads"] or report["reset"] != "independentSRAM"
            or report["sram_import_assumptions"] != {} or report["sram_write_lanes"] != 339
            or len(arrays) != 96 or sorted(arrays) != report["sram_instances"]):
        raise ValueError("missing closed SRAM reset theorem")
    from boom_axiom_graph import digest
    exports = {f"{k}.{ext}": digest(audit.parent / f"{k}.{ext}")
               for k in images for ext in ("ssa", "ops")}
    report.update(private_sha256=exports, physical_digests=DIGESTS, sram_theorem="independentSRAM",
                  sram_edge_theorems=["hwImport", "firrtlImport"],
                  sram_modules={k: [name for name in p if p[name] != l[name]]
                                for k, (p, l) in images.items()})
    audit.write_text(json.dumps(report, indent=2) + "\n")
    print("PASS independentSRAM for all reset-starting finite traces, "
          f"{report['sram_write_lanes']} ordered writes and no import premises", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", type=Path, default=ROOT / "build/native-hw/command")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        prove(*original_exports(tmp), args.proofs)
