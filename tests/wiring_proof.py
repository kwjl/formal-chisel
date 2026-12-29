#!/usr/bin/env python3
"""Recheck the linked private-cache data paths and reject RTL mutations."""

import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))

import buffers_proof
import wiring_proof

from build import lean


def reject(folder, name, code, marker):
    src = folder / (name + ".lean")
    src.write_text(code)
    binary = ROOT / ".tools/lean/bin/lean"
    result = subprocess.run(
        [
            os.getenv("LEAN", str(binary) if binary.is_file() else "lean"),
            "-DwarningAsError=true",
            src,
        ],
        env=dict(os.environ, LEAN_PATH=str(folder)),
        text=True,
        capture_output=True,
        check=False,
        timeout=90,
    )
    diagnostic = result.stdout + result.stderr
    if result.returncode != 1 or marker not in diagnostic:
        raise AssertionError("missing rejection for " + name + "\n" + diagnostic[:1200])


def check(product, folder):
    for name in (
        "NativeSystem.sv",
        "NativeMemory.sv",
        "NativePlatform.sv",
        "NativeResponses.sv",
        "NativeDevices.sv",
        "NativeFabric.sv",
        "BoomTile.sv",
        "fabric.json",
    ):
        shutil.copyfile(product / name, folder / name)
    top = folder / "NativeSystem.sv"
    tile = folder / "BoomTile.sv"
    wrapper, boom = top.read_text(), tile.read_text()

    def change(path, old, new, all_copies=False):
        orig = wrapper if path == top else boom
        if old not in orig:
            raise AssertionError("stale mutation " + old)
        path.write_text(orig.replace(old, new, -1 if all_copies else 1))

    def baseline(name):
        lean(
            folder,
            name + ".lean",
            (product / (name + ".lean")).read_text(),
            module=True,
        )

    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(baseline, ["Cache", "Memory", "Replay"]))
    baseline("CacheLink")
    for name, extract in [
        ("Wiring", wiring_proof.certificate),
        ("Buffers", buffers_proof.certificate),
        ("BufferGraph", buffers_proof.graph),
        ("Xbar", buffers_proof.crossbar),
        ("Grants", buffers_proof.grants),
    ]:
        text = extract(folder)
        assert text == (product / (name + ".lean")).read_text()
        lean(folder, name + ".lean", text, module=True)

    change(top, "manager (.*);", "manager (.valid(error), .*);")
    try:
        wiring_proof.certificate(folder)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted shorted manager outputs")

    # A different spelling with the same graph must pass.
    change(top, "manager (.*);", "manager (.clock(clock), .reset(reset), .*);")
    equivalent = wiring_proof.certificate(folder)
    lean(folder, "Alias.lean", equivalent, module=True)

    for name, before, after in [
        ("BadAXI", ".io_ar_ready(mem_axi4_0_ar_ready)", ".io_ar_ready(mem_axi4_0_aw_ready)"),
        ("BadProbe", "auto_buffer_out_b_bits_source[0]", "auto_buffer_out_b_bits_source[1]"),
        ("BadID", ".auto_hartid_in(10'd0)", ".auto_hartid_in(10'd1)"),
        ("BadIRQ", ".auto_int_local_in_1_0(msip[0])", ".auto_int_local_in_1_0(mtip[0])"),
        ("BadDepth", "NativeMemory #(.DEPTH(8))", "NativeMemory #(.DEPTH(4))"),
        ("BadBurst", "mem_axi4_0_ar_bits_len = 8'd1", "mem_axi4_0_ar_bits_len = 8'd2"),
        ("BadClock", ".clock(clock)", ".clock(reset)"),
    ]:
        change(top, before, after)
        reject(folder, name, wiring_proof.certificate(folder), "type mismatch")

    # Deliberately keep these mutations well typed. Require a Lean proof
    # failure beyond the shape guards and the SystemVerilog type check.
    change(
        top,
        "assign ready = platform_ready && !pause;",
        "assign ready = platform_ready && pause;",
    )
    reject(folder, "BadReady", wiring_proof.certificate(folder), "tactic 'rfl' failed")
    change(top, "fault = fabric_fault || memory_fault", "fault = fabric_fault && memory_fault")
    reject(folder, "BadFault", wiring_proof.certificate(folder), "type mismatch")
    change(top, "io_resp_ready(mem_resp_ready)", "io_resp_ready(!mem_resp_ready)")
    reject(folder, "BadMaster", wiring_proof.certificate(folder), "tactic 'rfl' failed")
    change(top, "io_valid(valid && !pause)", "io_valid(valid)")
    reject(folder, "BadPause", wiring_proof.certificate(folder), "tactic 'rfl' failed")
    change(top, "io_mem_rdata(mem_resp_data)", "io_mem_rdata(device_rdata)")
    reject(folder, "BadReply", wiring_proof.certificate(folder), "tactic 'rfl' failed")
    change(
        top,
        ".auto_buffer_out_e_ready(auto_buffer_out_e_ready[0])",
        ".auto_buffer_out_e_ready(auto_buffer_out_a_ready[0])",
    )
    reject(folder, "BadTile", wiring_proof.certificate(folder), "type mismatch")
    for name, before, after in [
        ("BadRam", "Memory[W0_addr] <= W0_data;", "Memory[~W0_addr] <= W0_data;"),
        ("BadWrite", ".W0_addr (enq_ptr_value)", ".W0_addr (deq_ptr_value)"),
        (
            "BadPack",
            "io_deq_bits_data = _ram_ext_R0_data[128:1]",
            "io_deq_bits_data = _ram_ext_R0_data[127:0]",
        ),
        ("BadQueue", "io_deq_valid = ~empty;", "io_deq_valid = empty;"),
        (
            "BadChannel",
            ".io_deq_ready        (auto_out_a_ready)",
            ".io_deq_ready        (auto_out_c_ready)",
        ),
    ]:
        change(tile, before, after, name == "BadQueue")
        reject(folder, name, buffers_proof.graph(folder), "counterexample")
    change(
        tile,
        "auto_anon_out_d_bits_source == 4'h8",
        "auto_anon_out_d_bits_source == 4'h7",
    )
    reject(folder, "BadCrossbar", buffers_proof.crossbar(folder), "counterexample")
    fabric = folder / "NativeFabric.sv"
    before = "auto_buffer_out_d_bits_param[h] = 0;"
    sv = fabric.read_text()
    assert sv.count(before) == 1
    fabric.write_text(sv.replace(before, before.replace("= 0", "= 1")))
    reject(folder, "BadGrant", buffers_proof.grants(folder), "decide")
    print(
        "PASS BOOM wrapper, buffer, grant and crossbar proofs and twenty-one RTL mutations"
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(
            Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64",
            Path(tmp),
        )
