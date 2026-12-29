#!/usr/bin/env python3
"""Replay the private BOOM proofs on emitted RTL and targeted mutations."""

import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

from probe_proof import certificate, modules

from build import lean as compile_lean


def check_modules(out):
    """Compile the exact product imports in a fresh module directory."""
    parts = modules(out)
    lean = ROOT / ".tools/lean/bin/lean"
    binary = os.getenv("LEAN") or (str(lean) if lean.is_file() else "lean")

    def check(name):
        src = out / name
        src.write_text(parts[name])
        subprocess.run(
            [
                binary,
                "-DwarningAsError=true",
                "--root=" + str(out),
                "-o",
                src.with_suffix(".olean"),
                src,
            ],
            env=dict(os.environ, LEAN_PATH=str(out)),
            check=True,
            timeout=90,
        )

    check("ProbeBase.lean")
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(check, ["Probe.lean", "ProbeUnit.lean", "Writeback.lean"]))


def prove(out, expected=(), *, snoop=False):
    if snoop:
        compile_lean(out, "ProbeBase.lean", modules(out)["ProbeBase.lean"], module=True)
        code = (ROOT / "formal/Snoop.lean.in").read_text()
        src = out / "Snoop.lean"
    else:
        code = certificate(out)
        src = out / "Probe.lean"
    src.write_text(code)
    lean = ROOT / ".tools/lean/bin/lean"
    proc = subprocess.run(
        [
            os.getenv("LEAN") or (str(lean) if lean.is_file() else "lean"),
            "-DwarningAsError=true",
            src,
        ],
        env=dict(os.environ, LEAN_PATH=str(out)),
        text=True,
        capture_output=True,
        timeout=90,
        check=False,
    )
    diagnostics = proc.stdout + proc.stderr
    bad = set()
    for line in re.findall(
        re.escape(src.name) + r":(\d+):\d+: error: .*counterexample", diagnostics
    ):
        prefix = "\n".join(code.splitlines()[: int(line)])
        bad.add(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    if (
        proc.returncode != int(bool(expected))
        or not set(expected) <= bad
        or diagnostics.count("error:") != len(bad)
    ):
        raise AssertionError(
            f"expected counterexamples for {expected}, got {bad}: {diagnostics[:1200]}"
        )


def test(product):
    tile = (product / "BoomTile.sv").read_text()
    with tempfile.TemporaryDirectory() as d:
        out = Path(d)
        src = out / "BoomTile.sv"
        src.write_text(tile)
        check_modules(out)
        altered = tile
        for old, new in [
            ("io_wb_req_ready ? 4'h9 : state", "io_wb_req_ready ? 4'h9 : 4'h9"),
            (
                "io_meta_write_bits_data_coh_state =\n    _GEN ?",
                "io_meta_write_bits_data_coh_state =\n    1'b1 ?",
            ),
            ("wb_buffer_2 <= io_data_resp;", "wb_buffer_2 <= ~io_data_resp;"),
            (
                "io_out_bits_voluntary = ~io_in_0_valid;",
                "io_out_bits_voluntary = io_in_0_valid;",
            ),
            (
                "auto_out_c_bits_data = muxState_0 ? _wb_io_release_bits_data",
                "auto_out_c_bits_data = muxState_0 ? ~_wb_io_release_bits_data",
            ),
        ]:
            assert old in altered
            altered = altered.replace(old, new, 1)
        src.write_text(altered)
        prove(out, ("toN", "reply_step", "buffer_step", "c_step", "dirty_barrier"))
        # A corrupt captured address breaks tracking. A short C burst
        # counter could charge a continuation as another probe response.
        altered = tile
        for old, new in [
            (
                "req_address <= io_req_bits_address;",
                "req_address <= ~io_req_bits_address;",
            ),
            (
                "_wb_io_release_bits_opcode[0] ? 8'h3",
                "_wb_io_release_bits_opcode[0] ? 8'h2",
            ),
        ]:
            assert altered.count(old) == 1
            altered = altered.replace(old, new)
        src.write_text(altered)
        prove(out, ("step", "track"), snoop=True)
        key = "(s2_tag_match_way_0)"
        src.write_text(tile.replace(key, "(8'hFF)"))
        prove(out, ("sampled",))
        # The state lookup must reach the probe through exactly the selected ways.
        key = "(prober_io_block_state_state)"
        assert tile.count(key) == 1
        src.write_text(tile.replace(key, "(2'b00)"))
        prove(out, ("sampled",))


if __name__ == "__main__":
    test(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64")
    print("BOOM probe, writeback and B/C routing proofs and mutations passed")
