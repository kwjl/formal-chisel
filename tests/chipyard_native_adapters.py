#!/usr/bin/env python3
"""Exercise the native CPU adapters using Icarus and optionally Verilator 5."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "cold/chipyard"
sys.path.insert(0, str(SOURCES))

import cva6
import ibex
from native_tree import write_tree
from sources import circt_verilog


def adapters(tmp: Path, simulate: bool):
    bench = ROOT / "tests/chipyard_native_axi.sv"
    subprocess.run(["iverilog", "-g2012", "-s", "test", "-o", "sim",
                    SOURCES / "NativeCVA6.sv", bench], cwd=tmp, check=True)
    subprocess.run(["vvp", "sim"], cwd=tmp, check=True, timeout=10)
    for name, top, builder, address in (("ibex", "NativeIbex", ibex, 0x10100),
                                         ("cva6", "NativeCVA6", cva6, 0x10080)):
        if name == "cva6" and not os.getenv("FC_EXTERNAL_CORES"):
            continue
        out = tmp / name
        out.mkdir()
        builder.build(out)
        rtl = SOURCES / f"{top}.sv"
        subprocess.run([circt_verilog(), "--ir-hw", "--single-unit", f"--top={top}",
                        "@filelist.f", rtl, "-o", os.devnull], cwd=out, check=True)
        if not simulate:
            continue
        write_tree(out, [name])
        rom = (out / "bootrom.bin").read_bytes()
        (out / "rom.hex").write_text("".join(
            f"{int.from_bytes(rom[i:i+16], 'little'):032x}\n" for i in range(0, len(rom), 16)))
        subprocess.run([os.environ.get("VERILATOR", "verilator"), "--binary", "--timing",
                        "-j", "4", "-Wno-fatal", "--top", "test", f"-DCPU={top}",
                        f"-DDTB_ADDRESS={address}", "-f", "filelist.f", rtl,
                        Path(__file__).resolve().with_suffix(".sv")], cwd=out, check=True)
        result = subprocess.check_output([out / "obj_dir/Vtest"], cwd=out, text=True, timeout=10)
        if not result.startswith("PASS "):
            raise AssertionError(result)
        print(f"{name} {result.splitlines()[0]}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verilator", action="store_true", help="also execute both actual cores")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        adapters(Path(temp), args.verilator)
