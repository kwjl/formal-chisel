#!/usr/bin/env python3
"""Recheck native BOOM forwarding, queues and timing on the linked tile."""

import json
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

import buffers_proof
import fabric_proof
from build import lean
from fabric_proof import FORMAL, module_proof, native_boom


def reject(out, name, code, expected):
    run = subprocess.run

    def captured(*args, **kwargs):
        return run(*args, **kwargs, capture_output=True)

    try:
        with patch("subprocess.run", captured):
            lean(out, "Mutant.lean", code, module=True, export=False)
    except subprocess.CalledProcessError as exc:
        diagnostics = (exc.stdout + exc.stderr).decode()
        source = (out / "Mutant.lean").read_text().splitlines()
        for line in re.findall(r"Mutant.lean:(\d+):\d+: error: .*"
                               r"(?:counterexample|rfl|type mismatch)", diagnostics):
            decls = re.findall(r"^theorem (\w+)", "\n".join(source[:int(line)]), re.MULTILINE)
            if decls and decls[-1] == expected:
                print(f"PASS {name} rejected by {expected}", flush=True)
                return
        raise AssertionError(f"unexpected Lean failure for {name}: {diagnostics[:1000]}") from exc
    raise AssertionError(f"accepted {name}")


def shared_buffers(out, bindings):
    """Check the product's joint DCache import against standalone translation."""
    imports = []
    extract = fabric_proof.extract

    def counted(sv, top, *args, **kwargs):
        imports.append((top, kwargs.get("root_instances")))
        return extract(sv, top, *args, **kwargs)

    with (ThreadPoolExecutor(max_workers=1) as pool,
          patch.object(fabric_proof, "extract", counted),
          patch.object(buffers_proof, "extract", counted)):
        links = pool.submit(buffers_proof.native_links, out)
        proofs = fabric_proof.private_batch(
            out, {k: bindings[k] for k in ("Refill", "HazardBits", "ReplyBits")}, False,
            buffer_links=links)
    assert sorted(top for top, _ in imports) == [
        "BoomFrontend", "BoomNonBlockingDCache", "BoomTile",
    ], imports
    assert [roots for _, roots in imports if roots] == [{
        "BoomNonBlockingDCache": ("PrivateDCacheProbe", "dut"),
        "BoomMSHRFile": ("GrantHoldProbe", "dut"),
    }], imports
    return proofs["Buffers.lean"]


def check(product, out):
    source = (product / "BoomTile.sv").read_text()
    tile = out / "BoomTile.sv"
    tile.write_text(source)
    assert native_boom(out)
    bindings = json.loads((FORMAL / "modules.json").read_text())
    proofs = {
        "Buffers": buffers_proof.certificate,
        "BufferGraph": buffers_proof.graph,
        "Xbar": buffers_proof.crossbar,
        "BoomALU": lambda folder: module_proof(folder, "BoomALU", bindings["BoomALU"]),
        "Replay": lambda folder: module_proof(folder, "Replay", bindings["Replay"]),
    }
    for name, extract in proofs.items():
        lean(out, name + ".lean", extract(out), module=True)
        print(f"PASS native {name}", flush=True)

    # Well-typed RTL edits must fail the intended theorem, not just translation.
    for module, before, after, proof, theorem in [
        ("TLWidthWidget16", "out_a_valid = auto_anon_in_a_valid;",
         "out_a_valid = ~auto_anon_in_a_valid;", "Buffers", "buffer3_in_links"),
        ("BoomNonBlockingDCache", "assign auto_out_c_bits_corrupt =",
         "assign auto_out_c_bits_corrupt = state_0 ^",
         "Buffers", "corrupt_low"),
        ("Queue2_TLBundleD_a32d128s3k4z4c", "io_deq_bits_denied = _ram_ext_R0_data[129];",
         "io_deq_bits_denied = _ram_ext_R0_data[128];", "BufferGraph", "buffer3_step"),
        (bindings["Xbar"]["top"], "auto_anon_in_1_d_bits_source = 1'h0;",
         "auto_anon_in_1_d_bits_source = auto_anon_out_d_bits_source[0];", "Xbar", "route"),
        ("RocketALU", "assign io_cmp_out = ", "assign io_cmp_out = reset ^ ",
         "BoomALU", "timing_independent"),
        ("BranchKillableQueue", "{{valids_0},", "{{valids_1},", "Replay", "queueSelector"),
    ]:
        start = source.index(f"\nmodule {module}(")
        end = source.index("endmodule", start)
        body = source[start:end]
        if body.count(before) != 1:
            raise AssertionError(f"stale mutation in {module}")
        tile.write_text(source[:start] + body.replace(before, after) + source[end:])
        code = proofs[proof](out)
        if module == "BoomNonBlockingDCache":
            shared = shared_buffers(out, bindings)
            assert shared == code, "batched corrupt-bit proof differs from standalone"
            code = shared
        reject(out, module, code, theorem)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 tests/native_buffer_proof.py <native BOOM product>")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]), Path(tmp))
