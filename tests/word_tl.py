"""Check the blocking CPU bridge and optionally boot the public Ibex model."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "cold/chipyard"
BRIDGE = SOURCES / "NativeWordTL.sv"
IBEX = SOURCES / "WordIbex.sv"
BENCH = Path(__file__).resolve().with_suffix(".sv")
sys.path.insert(0, str(SOURCES))

import ibex
from native_tree import write_tree
from sources import circt_verilog


def test(out, boot):
    def run(*command):
        subprocess.run(command, cwd=out, check=True)

    def simulate(*command):
        result = subprocess.run(command, cwd=out, stdout=subprocess.PIPE, text=True, timeout=20, check=False)
        if result.returncode or not result.stdout.startswith("PASS "):
            raise AssertionError(result.stdout)
        print(result.stdout.splitlines()[0], flush=True)

    run("iverilog", "-g2012", "-s", "test", "-o", "sim", BRIDGE, BENCH)
    simulate("vvp", "sim")
    ibex.build(out)
    for top, sources in (("NativeWordTL", [BRIDGE]), ("WordIbex", ["@filelist.f", IBEX])):
        run(circt_verilog(), "--single-unit", "--ir-hw", "-DSYNTHESIS", f"--top={top}",
            *sources, "-o", os.devnull)
    if boot:
        write_tree(out, ["ibex"])
        image = (out / "bootrom.bin").read_bytes()
        (out / "rom.hex").write_text("".join(
            f"{int.from_bytes(image[i:i+16], 'little'):032x}\n" for i in range(0, len(image), 16)))
        run(os.getenv("VERILATOR", "verilator"), "--binary", "--timing", "-j", "4",
            "-Wno-fatal", "--top", "test", "-DFC_IBEX_BOOT", "-f", "filelist.f", IBEX, BRIDGE, BENCH)
        simulate(out / "obj_dir/Vtest")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boot", action="store_true", help="run real Ibex in Verilator 5")
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp), parser.parse_args().boot)
