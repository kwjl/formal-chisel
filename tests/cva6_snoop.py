"""Check snoop/AXI response races at the pinned CVA6 write-through cache."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

from adapter_boot import simulate

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import cva6


def check_proof(out):
    local = ROOT / ".tools/lean/bin/lean"
    lean = os.environ.get("LEAN", str(local) if local.is_file() else "lean")
    cert = out / "Snoop.lean"
    cert.write_text(cva6.proof(out))
    subprocess.run([lean, "-DwarningAsError=true", cert], check=True)
    changed = out / "invalid"
    changed.mkdir()
    file = f"{cva6.TOP}.sv"
    rtl = (out / file).read_text()
    (changed / file).write_text(rtl.replace("fc_inv_address[11:6]", "fc_inv_address[10:5]"))
    cert.write_text(cva6.proof(changed))
    invalid = subprocess.run([lean, cert], text=True, capture_output=True, check=False)
    if not invalid.returncode or "counterexample" not in invalid.stdout + invalid.stderr:
        raise AssertionError("Lean missed an incorrect CVA6 snoop selector")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        cva6.coherent_build(out)
        check_proof(out)
        simulate(out, Path(__file__).resolve().with_suffix(".sv"), "PASS CVA6 snoops")
