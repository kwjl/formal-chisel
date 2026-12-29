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
import fabric_proof


def native(code):
    return f"import Std.Tactic.BVDecide\nnamespace NativeSystem\n{code}\nend NativeSystem\n"


def check(out, name, code, failures=(), *, emit=False):
    file = out / f"{name}.lean"
    file.write_text(code)
    local = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (str(local) if local.is_file() else "lean")
    args = [lean, "-DwarningAsError=true", f"--root={out}"]
    if emit:
        args.extend(["-o", out / f"{name}.olean"])
    proc = subprocess.run(
        [*args, file],
        env=dict(os.environ, LEAN_PATH=str(out)),
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    diagnostics = proc.stdout + proc.stderr
    rejected = set()
    for pos, error in re.findall(rf"{name}\.lean:(\d+):\d+: error: (.*)", diagnostics):
        if not any(x in error for x in ("counterexample", "unsolved goals", "type mismatch", "tactic")):
            continue
        prefix = "\n".join(code.splitlines()[: int(pos)])
        found = re.findall(r"^(?:private )?theorem (\w+)", prefix, re.MULTILINE)
        if found:
            rejected.add(found[-1])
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
        check(out, "Memory", native(axi_proof.certificate(out)), emit=True)
        check(out, "MemoryRTL", axi_proof.refinement(out))
        check(out, "Directory", native(fabric_proof.directory_obligation(out)))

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
    check(
        out, "Directory", native(fabric_proof.directory_obligation(out)),
        ["directory_step", "accepted_onehot"],
    )

    # Unlike a batch mutation, each fault must independently change the
    # transition at some pin or state bit. Keep the checked spec unchanged.
    for edit in (
        ("available = ~live", "available = live"),
        ("io_resp_tag = tag[ret]", "io_resp_tag = tag[r]"),
        ("low_data[r] <= io_r_bits_data", "low_data[b] <= io_r_bits_data"),
        ("second ? mask[w][15:8]", "second ? mask[w][7:0]"),
        ("writes[write_tail[PTR-1:0]] <= slot", "writes[read_tail[PTR-1:0]] <= slot"),
        ("if (second) begin", "if (!second) begin"),
    ):
        mutate(out, "NativeMemory", [edit])
        check(out, "MemoryRTL", axi_proof.refinement(out), ["memory_step"])

    mutate(out, "NativeMemory", [])
    mutate(
        out,
        "NativeResponses",
        [
            ("refill_address = {sector[mem_resp_tag]", "refill_address = {sector[tag]"),
            ("!mem_resp_error && reading", "mem_resp_error && reading"),
        ],
    )
    check(out, "Memory", native(axi_proof.certificate(out)), ["response_step"])

    mutate(out, "NativeMemory", [("endmodule", "always @(posedge clock) live <= 0;\nendmodule")])
    try:
        axi_proof.refinement(out)
    except ValueError as err:
        if "unsupported operation llhd.sig" not in str(err):
            raise
    else:
        raise AssertionError("accepted unmodeled second register writer")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder))
    print("PASS AXI and directory RTL for all queue depths, 1/3/64 clients and semantic mutations")
