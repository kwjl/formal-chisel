#!/usr/bin/env python3
"""Check BOOM replay authority and reject queue and MSHR mutations."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

from replay_proof import certificate


def prove(out, expected=()):
    code = certificate(out)
    src = out / "Replay.lean"
    src.write_text(code)
    lean = ROOT / ".tools/lean/bin/lean"
    proc = subprocess.run(
        [
            os.getenv("LEAN") or (str(lean) if lean.is_file() else "lean"),
            "-DwarningAsError=true",
            src,
        ],
        text=True,
        capture_output=True,
        timeout=90,
        check=False,
    )
    diagnostics = proc.stdout + proc.stderr
    bad = set()
    for line in re.findall(
        r"Replay.lean:(\d+):\d+: error: .*counterexample", diagnostics
    ):
        prefix = "\n".join(code.splitlines()[: int(line)])
        bad.add(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    if (
        proc.returncode != int(bool(expected))
        or not set(expected) <= bad
        or diagnostics.count("error:") != len(bad)
    ):
        raise AssertionError(
            f"expected counterexamples for {expected}, got {bad}: {diagnostics[:1200]}"
        )


def test(product):
    tile = (product / "BoomTile.sv").read_text()
    with tempfile.TemporaryDirectory() as d:
        out = Path(d)
        src = out / "BoomTile.sv"
        src.write_text(tile)
        prove(out)
        old = "~((_state_T_37 | _state_T_38"
        assert tile.count(old) == 1
        src.write_text(tile.replace(old, "~((1'b0 & _state_T_37 | _state_T_38"))
        prove(out, ("control",))
        for original, changed in [
            ("uops_7_mem_cmd <= io_enq_bits_uop_mem_cmd;", "uops_7_mem_cmd <= 5'h1;"),
            ("(io_mem_grant_bits_param),", "(2'h0),"),
            ("(io_req_uop_mem_cmd),", "(5'h1),"),
        ]:
            assert original in tile
            src.write_text(tile.replace(original, changed))
            try:
                certificate(out)
            except ValueError:
                pass
            else:
                raise AssertionError(f"accepted mutation to {original}")


if __name__ == "__main__":
    test(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64")
    print("BOOM MSHR replay authority and mutation checks passed")
