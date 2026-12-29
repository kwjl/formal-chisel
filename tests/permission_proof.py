"""Check actual private BOOM metadata paths and require localized counterexamples."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

from permission_proof import certificate


def mutate(sv, module, before, after):
    start = sv.index("\nmodule " + module + "(")
    end = sv.index("\nendmodule", start)
    if sv.count(before, start, end) != 1:
        raise AssertionError(f"stale {module} mutation at {before}")
    return sv[:start] + sv[start:end].replace(before, after) + sv[end:]


def check(out, sv, failures=()):
    (out / "BoomTile.sv").write_text(sv)
    code = certificate(out)
    path = out / "Permission.lean"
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
    found = set()
    for line in re.findall(
        r"Permission.lean:(\d+):\d+: error: .*counterexample", diagnostics
    ):
        prefix = "\n".join(code.splitlines()[: int(line)])
        found.add(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    if proc.returncode != int(bool(failures)) or found != set(failures):
        raise AssertionError(f"expected {failures}, got {found}\n{diagnostics}")


def test(out, sv):
    check(out, sv)
    dc = "BoomNonBlockingDCache"
    # Disjoint cones allow one Lean invocation. Require a separate counterexample
    # at the intended theorem for every mutation in this batch.
    mutations = {
        "priority": (
            "Arbiter4_L1MetaWriteReq",
            "io_in_2_ready = ~_grant_T",
            "io_in_2_ready = _grant_T",
        ),
        "metadata_step": ("tag_array_64x176", "RW0_wmask[5]", "RW0_wmask[6]"),
        "install": (
            "BoomMSHR",
            "io_meta_write_bits_idx = req_addr[11:6]",
            "io_meta_write_bits_idx = req_addr[12:7]",
        ),
        "grant_authority": (
            "BoomMSHR",
            "_coh_on_grant_T == 4'hC",
            "_coh_on_grant_T == 4'hD",
        ),
        "read_request": (
            "Arbiter6_BoomL1MetaReadReq",
            "io_in_1_ready = ~io_in_0_valid",
            "io_in_1_ready = io_in_0_valid",
        ),
        "lookup": (
            dc,
            "s2_hit_state_REG_5_state <= _meta_0_io_resp_5_coh_state",
            "s2_hit_state_REG_5_state <= _meta_0_io_resp_4_coh_state",
        ),
        "normal_gates": (
            dc,
            "& ~_mshrs_io_block_hit_0 | ~_GEN_3",
            "& _mshrs_io_block_hit_0 | ~_GEN_3",
        ),
    }
    broken = sv
    for edit in mutations.values():
        broken = mutate(broken, *edit)
    check(out, broken, mutations.keys())
    for before, after in (
        (
            ".io_meta_write_ready         (_metaWriteArb_io_in_1_ready),",
            ".io_meta_write_ready (_metaWriteArb_io_in_0_ready),",
        ),
        ("(s2_tag_match_way_0),", "(8'h00),"),
    ):
        broken = mutate(sv, dc, before, after)
        (out / "BoomTile.sv").write_text(broken)
        try:
            certificate(out)
        except ValueError as exc:
            if "expected .io_" not in str(exc):
                raise
        else:
            raise AssertionError(f"unchecked probe pin {before}")


if __name__ == "__main__":
    product = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64"
    with tempfile.TemporaryDirectory() as folder:
        test(Path(folder), (product / "BoomTile.sv").read_text())
    print("PASS BOOM private metadata and nine permission mutations")
