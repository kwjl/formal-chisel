"""Check the actual A/C arbiter and require starvation counterexamples."""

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

from fabric_proof import ingress_obligation as certificate


def check(out, clients, rtl, failure=None):
    (out / "fabric.json").write_text(json.dumps({"tiles": ["rocket"] * clients}))
    (out / "NativeFabric.sv").write_text(rtl)
    code = certificate(out)
    path = out / "Ingress.lean"
    path.write_text(code)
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
    if failure is None and proc.returncode == 0:
        return
    for line in re.findall(
        r"Ingress.lean:(\d+):\d+: error: .*counterexample", diagnostics
    ):
        prefix = "\n".join(code.splitlines()[: int(line)])
        if (
            re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1] == failure
            and proc.returncode == 1
        ):
            return
    raise AssertionError(
        f"expected failure {failure} at {clients} clients\n{diagnostics}"
    )


def test(out):
    sv = (RTL / "NativeFabric.sv").read_text()
    for n in (1, 3, 64):
        check(out, n, sv)
    # Both constant turns preserve one-hot safety yet starve one channel
    # under continuous contention. A fixed mask starves later harts.
    for before, after, failure in (
        ("favor_a <= is_c;", "favor_a <= 0;", "progress_step"),
        ("favor_a <= is_c;", "favor_a <= 1;", "progress_step"),
        ("a_priority <= ~(aw | (aw - 1'b1));", "a_priority <= '0;", "progress_step"),
        ("c_priority <= ~(cw | (cw - 1'b1));", "c_priority <= '0;", "progress_step"),
        ("a_pool & -a_pool", "a_pool", "exact_selection"),
        ("favor_a <= 0;", "favor_a <= c_priority[0];", "initialized"),
    ):
        if sv.count(before) != 1:
            raise AssertionError("stale scheduler mutation for " + before)
        check(out, 3, sv.replace(before, after), failure)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder))
    print("PASS A/C scheduler at 1, 3 and 64 harts and six arbitration mutations")
