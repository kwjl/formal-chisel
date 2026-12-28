#!/usr/bin/env python3
"""Optional Verilator 5 test of the SoC's generated ROM on standalone Ibex."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import ibex
from verify_system import check_rom


def run(system, tmp):
    sv = (system / "ChipyardSystem.sv").read_text()
    rom = check_rom(sv, "ibex", (system / "system.dtb").read_bytes())[:256]
    (tmp / "rom.hex").write_text("".join(f"{int.from_bytes(rom[i:i+4], 'little'):08x}\n"
                                        for i in range(0, 256, 4)))
    ibex.build(tmp)
    bench = Path(__file__).resolve().with_suffix(".sv")
    subprocess.run([
        os.environ.get("VERILATOR", "verilator"), "--binary", "--timing", "-j", "4",
        "-Wno-fatal", "-Wno-PINMISSING", "--top-module", "test", "-f", "filelist.f", bench,
    ], cwd=tmp, check=True)
    result = subprocess.check_output([tmp / "obj_dir/Vtest"], cwd=tmp, text=True, timeout=10)
    if "PASS Ibex" not in result:
        raise AssertionError(result)
    print(result.splitlines()[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", type=Path, nargs="?", default=ROOT / "build/chipyard/systems/ibex-1")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        run(args.system, Path(temp))
