#!/usr/bin/env python3
"""Elaborate relocated standalone Sodor RTL and execute a common RV32 program."""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import sodor
from sources import circt_verilog, source

VARIANTS = {
    "Sodor1Stage": (1, 2),
    "Sodor2Stage": (2, 2),
    "Sodor3Stage": (3, 2),
    "Sodor3Single": (3, 1),
    "Sodor5Stage": (5, 2),
    "SodorUCode": (0, 1),
}


def check(tmp, name, stages, ports):
    out = tmp / "out"
    top = sodor.build(out, stages, ports)
    if top != name:
        raise AssertionError(f"Expected {name}, got {top}")
    # Check the default fast output including its relocatable source list.
    moved = tmp / name
    out.rename(moved)
    files = (moved / "filelist.f").read_text().splitlines()
    if not {top + ".sv", "DatPath.sv", "CtlPath.sv", "SodorCSR.sv"} <= set(files):
        raise AssertionError(f"Incomplete hierarchy for {top}")
    if any(Path(f).is_absolute() or not (moved / f).is_file() for f in files):
        raise AssertionError(f"Non-portable filelist for {top}")
    subprocess.run([
        circt_verilog(), "--ir-hw", "--single-unit", f"--top={top}", "@filelist.f",
    ], check=True, cwd=moved, stdout=subprocess.DEVNULL)

    # Use the same native elaborator with CIRCT's Icarus-compatible output.
    simulate(tmp / (name + "-sim"), stages, ports)
    print(f"PASS {top} RV32 arithmetic, dependency, branch, memory, CSR, ECALL, MRET and MTIP")


def simulate(sim, stages, ports, *, remapped=False):
    top = sodor.build(sim, stages, ports, profile="icarus")
    defs = [f"-DCORE={top}", f"-DSTAGE={stages}"]
    if ports == 1:
        defs.append("-DSINGLE")
    if remapped:
        defs.append("-DREMAP_ADD")
    bench = Path(__file__).resolve().with_suffix(".sv")
    subprocess.run([
        "iverilog", "-g2012", "-s", "test", "-o", "sim", "-f", "filelist.f", *defs, bench,
    ], check=True, cwd=sim)
    result = subprocess.run(["vvp", "sim"], cwd=sim, text=True, stdout=subprocess.PIPE, timeout=10)
    if result.returncode or "PASS" not in result.stdout or "ERROR" in result.stdout:
        raise AssertionError(f"{top} failed\n{result.stdout}")


def check_source(tmp):
    # An upstream instruction-pattern change must affect both decoders.
    root = tmp / "sodor"
    shutil.copytree(source(*sodor.PIN), root)
    inst = root / "src/main/scala/sodor/common/instructions.scala"
    add = "0000000??????????000?????0110011"
    custom = "0000000??????????000?????0001011"
    inst.write_text(inst.read_text().replace(add, custom))
    with patch.object(sodor, "source", return_value=root):
        simulate(tmp / "custom-stage1", 1, 2, remapped=True)
        simulate(tmp / "custom-ucode", 0, 1, remapped=True)
    print("PASS re-encoded ADD through ListLookup and microcode dispatch")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check_source(Path(tmp))
        for name, (stages, ports) in VARIANTS.items():
            check(Path(tmp), name, stages, ports)
