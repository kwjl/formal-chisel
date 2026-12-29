"""Mutate the emitted BOOM cache SRAM, forwarding, store and writeback paths."""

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


def certificate(out):
    binding = json.loads((FORMAL / "modules.json").read_text())["Data"]
    return module_proof(out, "Data", binding)


def mutate(sv, module, before, after):
    start = sv.index("\nmodule " + module + "(")
    end = sv.index("\nendmodule", start)
    if sv.count(before, start, end) != 1:
        raise AssertionError(f"stale {module} data mutation at {before}")
    return sv[:start] + sv[start:end].replace(before, after) + sv[end:]


def verify(out, sv, failures=()):
    (out / "BoomTile.sv").write_text(sv)
    text = certificate(out)
    path = out / "Data.lean"
    path.write_text(text)
    binary = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (str(binary) if binary.is_file() else "lean")
    proc = subprocess.run(
        [lean, "-DwarningAsError=true", path],
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    diagnostics = proc.stdout + proc.stderr
    found = set()
    # The mux proof uses simplification by cases. All other obligations use SAT.
    for line, error in re.findall(r"Data.lean:(\d+):\d+: error: (.*)", diagnostics):
        prefix = "\n".join(text.splitlines()[: int(line)])
        names = re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)
        if not names:
            raise AssertionError(error)
        theorem = names[-1]
        if (
            "unsolved goals" if theorem == "one_hot_data" else "counterexample"
        ) in error:
            found.add(theorem)
    if proc.returncode != int(bool(failures)) or found != set(failures):
        raise AssertionError(f"expected {failures}, got {found}\n{diagnostics[:2400]}")


def test(out, sv):
    verify(out, sv)
    dc = "BoomNonBlockingDCache"
    bad = sv
    # Independent theorem inputs let one Lean invocation diagnose all five.
    mutations = {
        "write_step": ("array_256x128", "W0_en & W0_mask[0]", "W0_en & W0_mask[1]"),
        "aligned_store": ("AMOALU", "{8{io_mask[4]}}", "{8{io_mask[3]}}"),
        "bypass": (
            dc,
            "s2_req_0_addr[39:3] == s4_req_addr[39:3]",
            "s2_req_0_addr[39:4] == s4_req_addr[39:4]",
        ),
        "read_step": (
            "BoomWritebackUnit",
            "{req_idx, data_req_cnt[1:0], 4'h0}",
            "{req_idx, data_req_cnt[2:1], 4'h0}",
        ),
        "one_hot_data": (
            dc,
            "s2_tag_match_way_0[4] ? _data_io_resp_0_4",
            "s2_tag_match_way_0[3] ? _data_io_resp_0_4",
        ),
    }
    for edit in mutations.values():
        bad = mutate(bad, *edit)
    verify(out, bad, mutations.keys())
    verify(
        out,
        mutate(
            sv,
            "Arbiter2_L1DataWriteReq",
            "io_in_0_bits_wmask : 2'h3",
            "io_in_0_bits_wmask : 2'h1",
        ),
        ["write_step"],
    )
    verify(
        out,
        mutate(sv, dc, "(wb_io_data_resp),", "(128'h0),"),
        ["one_hot_data", "selectedData"],
    )
    verify(
        out,
        mutate(sv, "array_256x128", "Memory[_R0_addr_d0]", "Memory[R0_addr]"),
        ["rowLocal"],
    )
    for module, before, after in (
        (
            "BoomDuplicatedDataArray",
            "io_resp_0_4_REG <= _array_4_0_ext_R0_data",
            "io_resp_0_4_REG <= _array_3_0_ext_R0_data",
        ),
        (
            "BoomDuplicatedDataArray",
            ".W0_clk  (clock),",
            ".W0_clk  (~clock),",
        ),
    ):
        if before == ".W0_clk  (clock),":
            start = sv.index("module BoomDuplicatedDataArray(")
            assert sv.count(before, start, sv.index("endmodule", start)) == 8
            mutant = sv[:start] + sv[start:].replace(before, after, 1)
        else:
            mutant = mutate(sv, module, before, after)
        (out / "BoomTile.sv").write_text(mutant)
        try:
            certificate(out)
        except ValueError as exc:
            if not any(
                k in str(exc)
                for k in ("slice signal", "slice register", "slice dependency", "clock")
            ):
                raise
        else:
            raise AssertionError(f"accepted invalid SRAM connection {before}")


if __name__ == "__main__":
    product = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64"
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder), (product / "BoomTile.sv").read_text())
    print("PASS BOOM two-cycle data provenance and ten RTL mutations")
