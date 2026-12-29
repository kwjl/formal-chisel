"""Mutate the D to SRAM path and require localized Lean counterexamples."""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from fabric_proof import FORMAL, module_proof

from build import lean


def certificate(out):
    binding = json.loads((FORMAL / "modules.json").read_text())["Refill"]
    return module_proof(out, "Refill", binding)


def mutate(sv, name, before, after):
    start = sv.index("\nmodule " + name + "(")
    end = sv.index("\nendmodule", start)
    if sv.count(before, start, end) != 1:
        raise AssertionError(f"stale {name} mutation at {before}")
    return sv[:start] + sv[start:end].replace(before, after) + sv[end:]


def check(product, out):
    tile = (product / "BoomTile.sv").read_text()
    path = out / "BoomTile.sv"
    path.write_text(tile)
    assert certificate(out) == (product / "Refill.lean").read_text()
    for old, new in [
        (
            "lb_2_0 <= _mshrs_2_io_lb_write_bits_data;",
            "lb_2_0 <= _mshrs_3_io_lb_write_bits_data;",
        ),
        ("{lb_3_3}, {lb_3_2}", "{lb_3_2}, {lb_3_3}"),
        (
            "(_GEN_1[_mshrs_1_io_lb_read_offset])",
            "(_GEN_1[_mshrs_2_io_lb_read_offset])",
        ),
    ]:
        path.write_text(mutate(tile, "BoomMSHRFile", old, new))
        try:
            certificate(out)
        except ValueError as exc:
            if not re.search("undeclared slice|replica|nonuniform", str(exc)):
                raise
        else:
            raise AssertionError(f"bad refill accepted at {old}")
    tile = mutate(
        tile,
        "BoomMSHR",
        "r_beats1[1:0] & ~(_r_counter1_T[1:0])",
        "r_beats1[1:0] & (_r_counter1_T[1:0])",
    )
    tile = mutate(
        tile,
        "Arbiter4_L1DataWriteReq",
        "io_in_2_valid ? io_in_2_bits_data : io_in_3_bits_data",
        "io_in_2_valid ? io_in_3_bits_data : io_in_2_bits_data",
    )
    path.write_text(tile)
    lean(out, "Data.lean", (product / "Data.lean").read_text(), module=True)
    code = certificate(out)
    src = out / "Refill.lean"
    src.write_text(code)
    exe = ROOT / ".tools/lean/bin/lean"
    proc = subprocess.run(
        [
            os.getenv("LEAN") or (str(exe) if exe.is_file() else "lean"),
            "-DwarningAsError=true",
            src,
        ],
        env=dict(os.environ, LEAN_PATH=str(out)),
        timeout=90,
        text=True,
        capture_output=True,
        check=False,
    )
    text = proc.stdout + proc.stderr
    lines = re.findall(r"Refill.lean:(\d+):\d+: error: .*counterexample", text)
    found = {
        re.findall(
            r"^theorem (\w+)", "\n".join(code.splitlines()[: int(n)]), re.MULTILINE
        )[-1]
        for n in lines
    }
    if (
        proc.returncode != 1
        or found != {"bank", "winner"}
        or len(lines) != text.count("error:")
    ):
        raise AssertionError(
            f"expected bank and winner counterexamples, saw {found}\n{text[:1200]}"
        )
    print("PASS BOOM D refill path and five RTL mutations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(
            Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64",
            Path(folder),
        )
