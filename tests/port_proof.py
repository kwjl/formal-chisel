"""Check scheduler progress, and require Lean counterexamples on RTL mutants."""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "cold/chipyard"
sys.path.insert(0, str(SOURCES))

import fabric_proof


def check(out, name, code, theorem=None):
    path = out / (name + ".lean")
    path.write_text(code)
    local = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (str(local) if local.is_file() else "lean")
    proc = subprocess.run(
        [
            lean,
            "-DwarningAsError=true",
            f"--root={out}",
            "-o",
            path.with_suffix(".olean"),
            path,
        ],
        env=dict(os.environ, LEAN_PATH=str(out)),
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    diagnostics = proc.stdout + proc.stderr
    if theorem is None and proc.returncode == 0:
        return
    # Lean must find a semantic counterexample in the intended proof.
    for line in re.findall(r"\.lean:(\d+):\d+: error: .*counterexample", diagnostics):
        prefix = "\n".join(code.splitlines()[: int(line)])
        if (
            re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1] == theorem
            and proc.returncode == 1
        ):
            return
    raise AssertionError(f"{name} expected failure {theorem}\n{diagnostics}")


def run(out):
    file = out / "NativeFabric.sv"
    sv = (SOURCES / file.name).read_text()
    file.write_text(sv)
    binding = json.loads((fabric_proof.FORMAL / "modules.json").read_text())["Slot"]
    slot = fabric_proof.module_proof(out, "Slot", binding)
    check(
        out,
        "Slot",
        "import Std\nnamespace NativeSystem\n" + slot + "\nend NativeSystem\n",
    )
    for depth in (8, 16, 4):
        (out / "fabric.json").write_text(json.dumps({"transactions": depth}))
        check(out, "Ports", fabric_proof.port_obligation(out))
        check(out, "Selection", (ROOT / "formal/Selection.lean.in").read_text())
    for before, after, theorem in (
        (
            ".mask(continuation ? collecting : free_slots)",
            ".mask(free_slots)",
            "entry_ok",
        ),
        (
            ".mask((|upper) ? upper : mask)",
            ".mask(mask)",
            "choose",
        ),
        (".start(i_slot_q+1'b1)", ".start(i_slot_q)", "rules"),
        ("if (b_fire) b_sent_q <= 1", "if (b_fire) b_sent_q <= 0", "rules"),
        ("d_beat == d_last", "d_beat != d_last", "rules"),
        ("mem_busy <= !ready", "mem_busy <= ready", "rules"),
        ("cursor <= m + 1'b1", "cursor <= m", "rules"),
        (
            "assign issuable = phase == ISSUE",
            "assign issuable = phase == FREE",
            "gates",
        ),
        ("assign tag = 4'(m);", "assign tag = 4'd0;", "decode"),
        ("resp_tag == 4'(t)", "resp_tag != 4'(t)", "decode"),
        ("assign mem_sel = m == t", "assign mem_sel = m <= t", "decode"),
        (
            "matching_probe && b_slot == t",
            "matching_probe && b_slot != t",
            "handshake",
        ),
        (
            "assign c_collect = phase == COLLECT",
            "assign c_collect = phase == COMPLETE",
            "decode",
        ),
        ("d_req = phase == COMPLETE", "d_req = phase == SNOOP", "gates"),
    ):
        if sv.count(before) != 1:
            raise AssertionError(f"stale scheduler mutation for {before}")
        file.write_text(sv.replace(before, after))
        check(out, "Ports", fabric_proof.port_obligation(out), theorem)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder))
    print(
        "PASS selected slot phases and fair B/I/D/memory service at 4, 8 and 16 slots plus fourteen RTL mutants"
    )
