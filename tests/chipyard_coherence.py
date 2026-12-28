#!/usr/bin/env python3
"""Check TileLink-C arbitration, writeback and early/late GrantAck behavior."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from sources import circt_verilog


def check(n: int, tmp: Path):
    rtl = ROOT / "cold/chipyard/NativeCoherence.sv"
    bench = Path(__file__).resolve().with_suffix(".sv")
    subprocess.run([circt_verilog(), "--ir-hw", "--top=NativeCoherence", "-G", f"N={n}",
                    rtl, "-o", os.devnull], check=True, cwd=tmp)
    subprocess.run(["iverilog", "-g2012", "-s", "test", "-P", f"test.N={n}",
                    "-o", "sim", rtl, bench], check=True, cwd=tmp)
    result = subprocess.check_output(["vvp", "sim"], cwd=tmp, timeout=10, text=True)
    if f"PASS TL-C N={n}," not in result:
        raise AssertionError(result)
    print(result.splitlines()[0])


def boot(tmp: Path):
    import native_system as system

    # Reuse only within this test process. Each tile type is elaborated
    # from source and compiled for Icarus before any pair is linked.
    bounds = {k: system.compile_tile(k, 1, tmp / k, tmp, system.UPSTREAM, False, profile="icarus")
              for k in ("rocket", "boom")}
    for pair in (["rocket", "rocket"], ["boom", "boom"], ["rocket", "boom"]):
        kinds = list(dict.fromkeys(pair))
        if len(kinds) == 2:
            system.namespace_rocket(tmp)
        bus = system.negotiate(tmp, pair, [bounds[k]["endSourceId"] for k in pair])
        (tmp / "tiles.svh").write_text(system.coherent(tmp, bus, bounds))
        subprocess.run(["iverilog", "-g2012", "-s", "test", "-DRANDOMIZE_REG_INIT",
                        "-DRANDOMIZE_MEM_INIT", "-DRANDOM=32'h0", "-o", "pair",
                        *(f"{k.title()}Tile.sv" for k in kinds), "NativeCoherence.sv",
                        ROOT / "tests/chipyard_coherence_boot.sv"], cwd=tmp, check=True)
        result = subprocess.run(["vvp", "pair"], cwd=tmp, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, timeout=120)
        passed = [line for line in result.stdout.splitlines() if line.startswith("PASS handoff")]
        if result.returncode or not passed or "ERROR" in result.stdout:
            raise AssertionError(f"{pair} handoff failed\n{result.stdout[-2048:]}")
        print(f"{' + '.join(pair)} {passed[0]}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boot", action="store_true", help="also compile and simulate CPU pairs")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for harts in (1, 2, 3, 64):
            check(harts, Path(tmp))
        if args.boot:
            boot(Path(tmp))
