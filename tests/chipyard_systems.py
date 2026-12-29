#!/usr/bin/env python3
"""Independent checks on a published ChipyardSystem matrix, with no Scala rerun."""

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from build import public, SYSTEM
from sources import circt_verilog
from verify_system import certificate, check_rom


def check(directory: Path, core: str, n: int):
    out = directory / f"{core}-{n}"
    manifest = json.loads((out / "manifest.json").read_text())
    if (manifest["core"], manifest["harts"], manifest["mode"]) != (core, n, "systems"):
        raise AssertionError(f"Inconsistent configuration for {out}")
    for filename, digest in manifest["sha256"].items():
        with (out / filename).open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise AssertionError(f"Stale output {out / filename}")
    if certificate(out, core, n) != (out / "HartId.lean").read_text():
        raise AssertionError(f"Stale hart-ID proof for {out}")
    if core == "ibex":
        dtb = (out / "system.dtb").read_bytes()
        rtl = (out / "ChipyardSystem.sv").read_text()
        for sv, tree in ((rtl, dtb[:-1] + bytes([dtb[-1] ^ 1])),
                         (rtl.replace(".DM_HALT_ADDR(2048)", ".DM_HALT_ADDR(0)"), dtb)):
            try:
                check_rom(sv, core, tree)
            except ValueError:
                continue
            raise AssertionError("Accepted inconsistent Ibex debug/ROM configuration")
    # Elaborate through the HW dialect as a separate check beyond Moore import.
    subprocess.run([circt_verilog(), "--ir-hw", "--single-unit", "-DSYNTHESIS",
                    "--top=ChipyardSystem", "@filelist.f", "-o", os.devnull],
                   cwd=out, check=True)
    print(f"PASS {out.name} CIRCT HW, device tree and proof binding", flush=True)


if __name__ == "__main__":
    base = ROOT / "build/chipyard/systems"
    check(base, "boom", 64)
    for name in public(SYSTEM):
        check(base, name, 2 if name == "mixed" else 1)
