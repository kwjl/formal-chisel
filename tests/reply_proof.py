"""Independent counterexamples for changed D source and E sink logic."""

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


def translate(folder, name):
    binding = json.loads((FORMAL / "modules.json").read_text())[name]
    return module_proof(folder, name, binding)


def mutate(text, old, new):
    if text.count(old) != 1:
        raise AssertionError(f"stale mutation at {old!r}")
    return text.replace(old, new)


def check(product, folder):
    path = folder / "BoomTile.sv"
    tile = (product / path.name).read_text()
    path.write_text(tile)
    for name in ("ReplyA", "ReplyBits"):
        assert (product / (name + ".lean")).read_text() == translate(folder, name)
    # This connection leaves no expression to translate. The extractor
    # must instead reject the mismatched instance pin.
    old = ".io_mem_finish_bits_sink        (_mshrs_1_io_mem_finish_bits_sink)"
    path.write_text(mutate(tile, old, old.replace("mshrs_1", "mshrs_2")))
    try:
        translate(folder, "ReplyBits")
    except ValueError as exc:
        if "undriven observed wire" not in str(exc):
            raise
    else:
        raise AssertionError("swapped MSHR sink accepted")

    header = (
        (product / "HazardBits.lean").read_text().split("def hOut ")[0]
        + """
end NativeSystem.Hazard
namespace NativeSystem.ReplyPath
scoped macro "slot_decide" : tactic =>
  `(tactic| bv_decide -structures -fixedInt -enums -embeddedConstraintSubst -andFlattening)
"""
    )
    # Recheck the identical local lemmas with one RTL fault at a time.
    # This avoids recompiling the full import graph for each mutant.
    for old, new, goal in [
        (
            "assign io_mem_acquire_bits_address = {req_addr[31:6], 6'h0};",
            "assign io_mem_acquire_bits_address = {req_addr[31:6], 6'h0} ^ 32'h40;",
            "issuedA",
        ),
        (
            "assign io_mem_access_bits_size = _io_mem_access_bits_T_16 ? 4'h0 : _GEN;",
            "assign io_mem_access_bits_size = _io_mem_access_bits_T_16 ? 4'h0 : _GEN ^ 4'h4;",
            "unlocked",
        ),
        (
            "grantack_bits_sink <= io_mem_grant_bits_sink;",
            "grantack_bits_sink <= io_mem_grant_bits_sink ^ 4'h1;",
            "capture",
        ),
        (
            "io_mem_grant_bits_source == 3'h3;",
            "io_mem_grant_bits_source == 3'h0;",
            "routing",
        ),
        (
            "winner_1_3) ? _mshrs_3_io_mem_finish_bits_sink",
            "winner_1_3) ? _mshrs_3_io_mem_finish_bits_sink ^ _mshrs_2_io_mem_finish_bits_sink",
            "routing",
        ),
        (
            "io_mem_finish_ready & (beatsLeft_1 ? state_1_1 : _GEN_12[0])",
            "io_mem_finish_ready & (beatsLeft_1 ? state_1_1 : _GEN_12[1])",
            "routing",
        ),
    ]:
        path.write_text(mutate(tile, old, new))
        if goal in ("issuedA", "unlocked"):
            code = translate(folder, "ReplyA")
            code = header + code[code.index("def holdHW ") :]
        else:
            code = translate(folder, "ReplyBits")
            code = (
                header
                + code[code.index("def ackHW ") : code.index("theorem counter_step")]
            )
        src = folder / "Reply.lean"
        src.write_text(code)
        binary = ROOT / ".tools/lean/bin/lean"
        result = subprocess.run(
            [
                os.getenv("LEAN") or (str(binary) if binary.is_file() else "lean"),
                "-DwarningAsError=true",
                src,
            ],
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
        msg = result.stdout + result.stderr
        found = re.search(r"Reply.lean:(\d+):\d+: error: .*counterexample", msg)
        if (
            result.returncode != 1
            or msg.count("error:") != 1
            or not found
            or re.findall(
                r"^theorem (\w+)",
                "\n".join(code.splitlines()[: int(found[1])]),
                re.MULTILINE,
            )[-1]
            != goal
        ):
            raise AssertionError(
                f"expected {goal} counterexample at {old}\n{msg[:1200]}"
            )
    print("PASS BOOM transaction matching and seven A/D/E RTL mutations")


if __name__ == "__main__":
    product = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64"
    with tempfile.TemporaryDirectory() as tmp:
        check(product, Path(tmp))
