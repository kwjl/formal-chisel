#!/usr/bin/env python3
"""Test the shared TL-C and write-through coherence point at each multi-miss depth."""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SOURCES = Path(__file__).resolve().parents[1] / "cold/chipyard"
FABRIC = SOURCES / "NativeFabric.sv"
BENCH = Path(__file__).resolve().with_suffix(".sv")
sys.path.insert(0, str(SOURCES))

from sources import circt_verilog


def test(out):
    def run(*args):
        subprocess.run(args, cwd=out, check=True, timeout=30)

    circt = circt_verilog()
    firtool = os.environ.get("FIRTOOL") or shutil.which("firtool", path=str(Path(circt).parent))
    verilator = os.environ.get("VERILATOR") or shutil.which("verilator")

    def check(*params):
        run(
            circt,
            "--ir-hw",
            "--single-unit",
            "-DSYNTHESIS",
            "--top=NativeFabric",
            *(f"-G{p}" for p in params),
            FABRIC,
            "-o",
            "fabric.mlir",
        )
        if verilator:
            run(verilator, "--lint-only", "--top-module", "NativeFabric", *(f"-G{p}" for p in params), FABRIC)

    for clients, depth in ((4, 4), (4, 8), (4, 16), (64, 8)):
        simulate = (
            "iverilog",
            "-g2012",
            "-s",
            "test",
            f"-Ptest.N={clients}",
            f"-Ptest.DEPTH={depth}",
            "-o",
            "sim",
        )
        run(*simulate, FABRIC, BENCH)
        run("vvp", "sim")
        check(f"N={clients}", f"DEPTH={depth}", f"WT={clients}'hc", f"PROBE_SOURCES={4 * clients}'h0053")
        if firtool:
            run(
                firtool,
                "--format=mlir",
                "--verilog",
                # Aggregate source-location comments can overflow Icarus's lexer at N=64.
                "--lowering-options=disallowLocalVariables,noAlwaysComb,locationInfoStyle=none",
                "fabric.mlir",
                "-o",
                "lowered.sv",
            )
            run(*simulate, "-DSYNTHESIS", "-DFC_FABRIC_LOWERED", "lowered.sv", BENCH)
            run("vvp", "sim")

    # Exercise zero-width index guards and a non-power-of-two client count.
    for clients in (1, 3):
        check(f"N={clients}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp))
