#!/usr/bin/env python3
"""Require actual Lean counterexamples on manager RTL mutations."""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

RTL = Path(__file__).resolve().parents[1] / "cold/chipyard"
sys.path.insert(0, str(RTL))

from fabric_proof import certificates, manager_wiring
from native_system import FABRIC_PROOFS, _prove_fabric

from build import lean


def reject(out, name, changes, theorem):
    sv = (RTL / "NativeFabric.sv").read_text()
    for before, after in changes:
        if sv.count(before) != 1:
            raise AssertionError("stale mutation: " + before)
        sv = sv.replace(before, after)
    (out / "NativeFabric.sv").write_text(sv)
    if not theorem:
        name = "RoutingFault.lean"
        code = manager_wiring(sv, {"N": 2, "DEPTH": 4})
    else:
        proofs = certificates(out)
        code = proofs[name].replace("import Slot", proofs["Slot.lean"], 1)
    path = out / name
    path.write_text(code)
    local = RTL.parents[1] / ".tools/lean/bin/lean"
    proc = subprocess.run(
        [
            os.getenv("LEAN") or (str(local) if local.is_file() else "lean"),
            "-DwarningAsError=true",
            path,
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    diagnostics = proc.stdout + proc.stderr
    if not theorem:
        assert proc.returncode == 1 and "type mismatch" in diagnostics, diagnostics
        return
    for line in re.findall(r"\.lean:(\d+):\d+: error: .*counterexample", diagnostics):
        prefix = "\n".join(code.splitlines()[: int(line)])
        if (
            re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1] == theorem
            and proc.returncode == 1
        ):
            return
    raise AssertionError("missing counterexample for " + theorem + "\n" + diagnostics)


def test(out):
    for name in ("NativeMemory.sv", "NativeResponses.sv"):
        shutil.copyfile(RTL / name, out / name)
    (out / "fabric.json").write_text(
        json.dumps({"tiles": ["rocket", "boom"], "transactions": 4})
    )
    inputs = {path.name: path.read_bytes() for path in out.iterdir()}
    inputs["NativeFabric.sv"] = (RTL / "NativeFabric.sv").read_bytes()
    if set(_prove_fabric(inputs, lean)) != FABRIC_PROOFS:
        raise AssertionError("incomplete manager proof")
    reject(out, "", [(".out_grant(grant)", ".out_grant(store)")], None)
    reject(out, "", [("if (save_result) result", "if (!save_result) result")], None)
    reject(out, "Transaction.lean", [("payload_n = modified;", "payload_n = data;")], "transactions")
    reject(out, "Monitor.lean", [("PARTIAL=1, BLOCK=6", "PARTIAL=1, BLOCK=5")],
           "decision_fields")
    reject(out, "Fabric.lean", [("&& !c_busy", "|| c_busy")], "preserve")
    reject(out, "Fabric.lean", [("!probes_pending", "probes_pending")], "rules")
    reject(
        out,
        "Transaction.lean",
        [("atomic_op_q == SC && !exclusive_q", "atomic_op_q == SC && exclusive_q")],
        "transactions",
    )
    reject(
        out,
        "Transaction.lean",
        [("wr ? mask", "!wr ? mask")],
        "sector_io",
    )
    reject(
        out,
        "Monitor.lean",
        [("reserved_size == sz", "reserved_size != sz")],
        "pass_iff",
    )
    reject(
        out,
        "Monitor.lean",
        [
            (
                "reserved_addr_q[31:6] == addr[31:6]",
                "reserved_addr_q[31:7] == addr[31:7]",
            )
        ],
        "next",
    )
    reject(
        out,
        "Monitor.lean",
        [("!resp_error && resp_op == LR", "resp_error && resp_op == LR")],
        "next",
    )
    reject(
        out,
        "Transaction.lean",
        [("{26'd0,beat_num,4'b0}", "{27'd0,beat_num,3'b0}")],
        "beat_address",
    )
    reject(
        out,
        "Transfer.lean",
        [("sz == 6 ? 2'd3", "sz == 6 ? 2'd2")],
        "seek_step",
    )
    reject(
        out,
        "Transfer.lean",
        [("cont && lane == beat_q", "cont && lane == 0")],
        "dirty_step",
    )
    reject(out, "", [(".resp_match(response_tag)", ".resp_match(!response_tag)")], None)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder))
    print(
        "PASS manager RTL mutations for line locks, probes, SC, write mask, LR, read beats and response wiring"
    )
