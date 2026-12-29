#!/usr/bin/env python3
"""Check AXI liveness and reject schedulers that still satisfy safety."""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from axi_proof_rtl import ROOT, axi_proof, mutate


def check(out, depth, failures=()):
    (out / "fabric.json").write_text(json.dumps({"transactions": depth}))
    graph = f"import Std\nnamespace NativeSystem\n{axi_proof.certificate(out)}\nend NativeSystem\n"
    (out / "Memory.lean").write_text(graph)
    template = (ROOT / "formal/AXILive.lean.in").read_text()
    code = template.replace("@depth@", str(depth)).replace(
        "@ptr@", str(depth.bit_length() - 1)
    )
    (out / "AXILive.lean").write_text(code)
    local = ROOT / ".tools/lean/bin/lean"
    args = [
        os.getenv("LEAN") or (str(local) if local.is_file() else "lean"),
        "-DwarningAsError=true",
        f"--root={out}",
    ]
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        [*args, "-o", out / "Memory.olean", out / "Memory.lean"],
        env=env,
        check=True,
        timeout=90,
    )
    result = subprocess.run(
        [*args, out / "AXILive.lean"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    log = result.stderr + result.stdout
    rejected = set()
    for pos, error in re.findall(r"AXILive.lean:(\d+):\d+: error: (.*)", log):
        if any(
            k in error
            for k in ("counterexample", "unsolved goals", "type mismatch", "tactic")
        ):
            prefix = "\n".join(code.splitlines()[: int(pos)])
            rejected.add(
                re.findall(r"^(?:private )?theorem (\w+)", prefix, re.MULTILINE)[-1]
            )
    if result.returncode != int(bool(failures)) or not set(failures) <= rejected:
        raise AssertionError(f"expected {failures}, got {rejected}\n{log}")


def test(out):
    mutate(out, "NativeResponses", [])
    mutate(out, "NativeMemory", [])
    for depth in (4, 8, 16):
        check(out, depth)
    mutate(
        out,
        "NativeMemory",
        [
            ("eligible = done & priority_mask", "eligible = done"),
            ("!reset && ar_head != read_tail", "io_aw_ready && ar_head != read_tail"),
        ],
    )
    check(out, 8, ["closer", "ar_service"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(directory))
    print(
        "PASS AXI liveness and rejection of fixed response priority and gated AR starvation"
    )
