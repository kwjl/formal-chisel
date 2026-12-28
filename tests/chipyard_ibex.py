#!/usr/bin/env python3
"""Compare packaged Ibex RTL with direct elaboration of the original wrapper."""

import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import ibex
from sources import circt_verilog, source


def modules(top, directory, files):
    data = subprocess.check_output(
        [circt_verilog(), "--ir-hw", "--single-unit", f"--top={top}", *files],
        cwd=directory,
        text=True,
    )
    # Ignore visibility only. The original top is private inside ChipyardIbex.
    return dict(re.findall(r"^  hw.module (?:private )?@(\w+)(\(.*?^  })", data, re.M | re.S))


def check(tmp):
    wrapper = source(*ibex.WRAPPER) / "src/main"
    core = source(*ibex.IBEX)
    directory = wrapper / "resources/vsrc"
    makefile = (directory / "Makefile").read_text()
    paths = re.findall(r"\$\(ibex_dir\)/(\S+\.sv)\b", makefile)
    includes = makefile.split("INC_DIR_NAMES ?=", 1)[1].splitlines()[0].split()
    # These four overrides distinguish IbexCoreParams from the bare SV defaults.
    expected = modules("IbexCoreBlackbox", directory, [
        "-DVERILATOR", "-G", "PMP_NUM_REGIONS=4", "-G", "DBG_HW_BREAK_NUM=1",
        "-G", "DM_HALT_ADDR=437323776", "-G", "DM_EXCEPTION_ADDR=437323784",
        *(f"-I{core / d}" for d in includes), *(core / path for path in paths),
        "IbexCoreBlackbox.sv",
    ])
    top = ibex.build(tmp / "out")
    (tmp / "out").rename(tmp / "moved")
    actual = modules(top, tmp / "moved", ["@filelist.f"])
    if top not in actual or not {"ibex_core", "ibex_register_file_ff", "ibex_multdiv_fast"} <= actual.keys():
        raise SystemExit("Incomplete Ibex hierarchy")
    del actual[top]
    if expected != actual:
        raise SystemExit("Ibex RTL differs from the upstream parameterized black box")

    scala = tmp / "scala"
    shutil.copytree(wrapper / "scala", scala)
    tile = scala / "IbexTile.scala"
    tile.write_text(tile.read_text().replace('rv32m: String = "RV32MFast"', 'rv32m: String = "RV32MSlow"'))
    if ibex.parameters(scala)["RV32M"] != 1:
        raise SystemExit("Scala RV32M setting ignored")
    print(f"PASS: Chipyard Ibex matches {len(expected)} elaborated upstream modules")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
