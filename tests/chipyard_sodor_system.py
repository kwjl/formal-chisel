#!/usr/bin/env python3
"""Exercise all integrated Sodor variants, including the generated boot ROM."""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

from build import SODOR
from native_system import negotiate
from native_tree import write_tree
import sodor_system
from sources import circt_verilog


def check_depth(out: Path):
    """A smaller DTIM negotiated by the caller must resize the emitted RAM."""
    out.mkdir()
    write_tree(out, ["sodor1"])
    bus = negotiate(out, ["sodor1"], [1])
    bus["regions"][0]["mask"] = 0x1ffff
    sodor_system.build(out, 1, 2, bus=bus)
    if "scratch_32768x32.sv" not in (out / "filelist.f").read_text().splitlines():
        raise AssertionError("Sodor ignored the scratchpad region mask")
    bus["regions"][0]["mask"] = 0x10001
    try:
        sodor_system.build(out, 1, 2, bus=bus)
    except ValueError as error:
        if "power-of-two" not in str(error):
            raise
    else:
        raise AssertionError("Accepted a discontiguous DTIM region")


def check(tmp: Path, name: str, stages: int, ports: int):
    for profile in ("fast", "icarus"):
        out = tmp / f"{name}-{profile}"
        out.mkdir()
        write_tree(out, [name])
        bus = negotiate(out, [name], [1])
        top = sodor_system.build(out, stages, ports, bus=bus, profile=profile)
        if profile == "fast":
            subprocess.run([circt_verilog(), "--ir-hw", "--single-unit", f"--top={top}",
                            "@filelist.f", "-o", "/dev/null"], cwd=out, check=True)
        else:
            bench = Path(__file__).resolve().with_suffix(".sv")
            subprocess.run(["iverilog", "-g2012", "-s", "test", "-o", "sim", "-f", "filelist.f",
                            bench], cwd=out, check=True)
            output = subprocess.check_output(["vvp", "sim"], cwd=out, text=True, timeout=10)
            if not output.startswith("PASS "):
                raise AssertionError(output)
            print(f"{name} {output.splitlines()[0]}", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check_depth(Path(temp) / "depth")
        for name, args in SODOR.items():
            check(Path(temp), name, *args)
