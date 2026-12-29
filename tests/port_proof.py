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
import port_proof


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
    slot = (
        (ROOT / "formal/Slot.lean.in")
        .read_text()
        .replace("@definitions@", fabric_proof.transitions(re.sub(r"//[^\n]*", "", sv)))
    )
    check(
        out,
        "Slot",
        "import Std\nnamespace NativeSystem\n" + slot + "\nend NativeSystem\n",
    )
    for depth in (8, 16, 4):
        (out / "fabric.json").write_text(json.dumps({"transactions": depth}))
        check(out, "Ports", port_proof.certificate(out))
        check(out, "Selection", (ROOT / "formal/Selection.lean.in").read_text())
    for before, after, theorem in (
        (
            "select_slot(continuation ? collecting : free_slots)",
            "select_slot(free_slots)",
            "entry_ok",
        ),
        (
            "rotate = select_slot((|upper) ? upper : mask);",
            "rotate = select_slot(mask);",
            "choose",
        ),
        ("rotate(i_req,inv+1'b1)", "rotate(i_req,inv)", "rules"),
        ("if (b_fire[h]) b_sent_q <= 1", "if (b_fire[h]) b_sent_q <= 0", "rules"),
        ("beat[d] == last[d]", "beat[d] != last[d]", "rules"),
        ("mem_busy <= !ready", "mem_busy <= ready", "rules"),
        ("cursor <= m + 1'b1", "cursor <= m", "rules"),
        (
            "issuable[t] = state[t] == ISSUE",
            "issuable[t] = state[t] == WAIT_MEM",
            "gates",
        ),
        ("assign tag = 4'(m);", "assign tag = 4'd0;", "decode"),
        ("4'(r) == resp_tag", "4'(r) != resp_tag", "decode"),
        ("ready && m == W'(t)", "ready && m <= W'(t)", "decode"),
        (
            "matching_probe && b_slot[src] == W'(t)",
            "matching_probe && b_slot[src] != W'(t)",
            "handshake",
        ),
        (
            "assign c_collect[h][t] = state[t] == COLLECT",
            "assign c_collect[h][t] = state[t] == COMPLETE",
            "decode",
        ),
        ("d_req[t] = state[t] == COMPLETE", "d_req[t] = state[t] == DELIVER", "gates"),
    ):
        if sv.count(before) != 1:
            raise AssertionError(f"stale scheduler mutation for {before}")
        file.write_text(sv.replace(before, after))
        check(out, "Ports", port_proof.certificate(out), theorem)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder))
    print(
        "PASS selected slot phases and fair B/I/D/memory service at 4, 8 and 16 slots plus fourteen RTL mutants"
    )
