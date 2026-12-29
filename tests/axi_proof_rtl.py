#!/usr/bin/env python3
"""Check generated RTL obligations and require specific Lean proof failures on mutants."""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RTL = ROOT / "cold/chipyard"
sys.path.insert(0, str(RTL))

import axi_proof
import directory_proof


def check(out, module, failures=()):
    code = f"import Std\nnamespace NativeSystem\n{module.certificate(out)}\nend NativeSystem\n"
    file = out / "ProductTest.lean"
    file.write_text(code)
    local = ROOT / ".tools/lean/bin/lean"
    proc = subprocess.run(
        [os.getenv("LEAN") or (str(local) if local.is_file() else "lean"), "-DwarningAsError=true", file],
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    diagnostics = proc.stdout + proc.stderr
    rejected = set()
    for pos, error in re.findall(r"ProductTest.lean:(\d+):\d+: error: (.*)", diagnostics):
        if not any(x in error for x in ("counterexample", "unsolved goals", "type mismatch", "tactic")):
            continue
        rejected.add(
            re.findall(r"^theorem (\w+)", "\n".join(code.splitlines()[: int(pos)]), re.MULTILINE)[-1]
        )
    if proc.returncode != int(bool(failures)) or not set(failures) <= rejected:
        raise AssertionError(f"expected rejections {failures}, got {rejected}\n{diagnostics}")


def mutate(out, name, pairs):
    file = out / f"{name}.sv"
    text = (RTL / file.name).read_text()
    for before, after in pairs:
        if text.count(before) != 1:
            raise AssertionError(f"stale mutation for {before}")
        text = text.replace(before, after)
    file.write_text(text)


def test(out):
    for name in ("NativeFabric", "NativeMemory", "NativeResponses"):
        mutate(out, name, [])
    for depth, n in ((4, 1), (8, 64), (16, 3)):
        (out / "fabric.json").write_text(json.dumps({"tiles": ["boom"] * n, "transactions": depth}))
        check(out, axi_proof)
        check(out, directory_proof)

    # Each mutant is legal SystemVerilog and reaches the Lean kernel.
    mutate(
        out,
        "NativeFabric",
        [
            ("allocated <= allocated | aw", "allocated <= allocated & aw"),
            ("<< owner[idx]", "<< ~owner[idx]"),
            ("a_pool & -a_pool", "a_pool | -a_pool"),
        ],
    )
    check(out, directory_proof, ["step_correct", "includes_owner", "accepted_onehot"])
    mutate(
        out,
        "NativeMemory",
        [
            ("available = ~live", "available = live"),
            ("io_resp_tag = tag[ret]", "io_resp_tag = tag[r]"),
            ("low_data[r] <= io_r_bits_data", "low_data[b] <= io_r_bits_data"),
            ("second ? mask[w][15:8]", "second ? mask[w][7:0]"),
            ("writes[write_tail[PTR-1:0]] <= slot", "writes[read_tail[PTR-1:0]] <= slot"),
            ("if (second) begin", "if (!second) begin"),
        ],
    )
    mutate(
        out,
        "NativeResponses",
        [
            ("refill_address = {sector[mem_resp_tag]", "refill_address = {sector[tag]"),
            ("!mem_resp_error && reading", "mem_resp_error && reading"),
        ],
    )
    check(
        out,
        axi_proof,
        [
            "fresh",
            "delivered",
            "data_step",
            "write_lanes",
            "cursors",
            "rings_step",
            "tagged_refill",
            "return_to_fabric",
        ],
    )

    mutate(out, "NativeMemory", [("endmodule", "always @(posedge clock) live <= 0;\nendmodule")])
    try:
        axi_proof.certificate(out)
    except ValueError as err:
        if "expected endmodule" not in str(err):
            raise
    else:
        raise AssertionError("accepted unmodeled second register writer")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder))
    print("PASS AXI and directory RTL for all queue depths, 1/3/64 clients and semantic mutations")
