"""Require concrete counterexamples for competing BOOM installation mutations."""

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


def modules(out):
    binding = json.loads((FORMAL / "modules.json").read_text())["HazardBits"]
    return {
        "HazardBits.lean": module_proof(out, "HazardBits", binding),
        "Hazard.lean": (FORMAL / "Hazard.lean.in").read_text(),
    }


def mutate(sv, name, before, after):
    start = sv.index("\nmodule " + name + "(")
    end = sv.index("\nendmodule", start)
    if sv.count(before, start, end) != 1:
        raise AssertionError(f"stale {name} mutation at {before}")
    return sv[:start] + sv[start:end].replace(before, after) + sv[end:]


def test(product, out):
    tile = (product / "BoomTile.sv").read_text()
    src = out / "BoomTile.sv"
    src.write_text(tile)
    for name, code in modules(out).items():
        assert code == (product / name).read_text(), f"stale product {name}"
    dc, mf, ms = "BoomNonBlockingDCache", "BoomMSHRFile", "BoomMSHR"
    for edit in [
        (dc, "(s2_req_0_addr),", "(s1_req_0_addr),"),
        (dc, "(_mshrs_io_probe_rdy),", "(_prober_io_req_ready),"),
        (mf, "(_mshrs_2_io_idx_bits),", "(_mshrs_1_io_idx_bits),"),
    ]:
        src.write_text(mutate(tile, *edit))
        try:
            modules(out)
        except ValueError as err:
            if not any(
                k in str(err) for k in ("undeclared slice", "undriven observed wire")
            ):
                raise
        else:
            raise AssertionError("accepted bad wiring " + edit[1])
    # Mutate separate obligations in one frontend pass. Require each
    # failure to be a Lean counterexample at the expected theorem.
    faults = {
        "advance": (
            ms,
            "io_prober_state_bits[11:6] != req_addr[11:6]",
            "io_prober_state_bits[11:6] == req_addr[11:6]",
        ),
        "permit": (
            ms,
            "_io_probe_rdy_T_8 & grantack_valid);",
            "_io_probe_rdy_T_8 & ~grantack_valid);",
        ),
        "suppress": (
            dc,
            "s2_type == 3'h1 & s2_valid_REG",
            "s2_type == 3'h2 & s2_valid_REG",
        ),
        "interlock": (
            mf,
            "idx_matches_0_3 & io_req_is_probe_0",
            "idx_matches_0_2 & io_req_is_probe_0",
        ),
        "gated": (dc, "& ~s2_send_nack_0;", "& s2_send_nack_0;"),
    }
    for edit in faults.values():
        tile = mutate(tile, *edit)
    src.write_text(tile)
    counterexamples(out, faults)


def counterexamples(out, faults):
    code = modules(out)["HazardBits.lean"]
    path = out / "HazardBits.lean"
    path.write_text(code)
    binary = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (str(binary) if binary.is_file() else "lean")
    result = subprocess.run(
        [lean, "-DwarningAsError=true", path],
        text=True,
        capture_output=True,
        timeout=90,
        check=False,
    )
    text = result.stdout + result.stderr
    found = set()
    for n in re.findall(r"HazardBits.lean:(\d+):\d+: error: .*counterexample", text):
        prefix = "\n".join(code.splitlines()[: int(n)])
        found.add(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    if (
        result.returncode != 1
        or set(faults) != found
        or text.count("error:") != len(found)
    ):
        raise AssertionError(f"expected {set(faults)}, got {found}\n{text[:1500]}")


if __name__ == "__main__":
    product = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64"
    with tempfile.TemporaryDirectory() as tmp:
        test(product, Path(tmp))
    print("PASS BOOM concurrent install and probe interlock, eight RTL mutations")
