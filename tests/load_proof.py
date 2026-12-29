"""Exercise linked BOOM DCache and LSU load paths with localized RTL faults."""

import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import buffers_proof
import load_proof as rtl

from build import lean


def mutate(sv, module, before, after):
    start = sv.index("\nmodule " + module + "(")
    end = sv.index("\nendmodule", start)
    if sv.count(before, start, end) != 1:
        raise AssertionError(f"stale {module} mutation at {before}")
    return sv[:start] + sv[start:end].replace(before, after) + sv[end:]


def reject(out, name, code, expected, diagnostic="counterexample"):
    path = out / name
    path.write_text(code)
    exe = ROOT / ".tools/lean/bin/lean"
    proc = subprocess.run(
        [
            os.getenv("LEAN") or (str(exe) if exe.is_file() else "lean"),
            "-DwarningAsError=true",
            path,
        ],
        env=dict(os.environ, LEAN_PATH=str(out)),
        timeout=120,
        text=True,
        capture_output=True,
        check=False,
    )
    text = proc.stdout + proc.stderr
    lines = re.findall(
        re.escape(name) + r":(\d+):\d+: error: .*" + re.escape(diagnostic), text
    )
    found = {
        re.findall(
            r"^(?:private )?theorem (\w+)",
            "\n".join(code.splitlines()[: int(n)]),
            re.MULTILINE,
        )[-1]
        for n in lines
    }
    if (
        proc.returncode != 1
        or found != set(expected)
        or text.count("error:") != len(lines)
    ):
        raise AssertionError(f"expected {expected}, got {found}\n{text[:1500]}")


def check_links(product, out, tile):
    path = out / "BoomTile.sv"
    baseline = (product / "Buffers.lean").read_text()
    assert buffers_proof.certificate(out) == baseline
    # Internal net names are immaterial once the pins are resolved by CIRCT.
    path.write_text(tile.replace("_lsu_io_dmem_s1_kill_0", "renamed_kill"))
    assert buffers_proof.certificate(out) == baseline

    path.write_text(
        mutate(
            tile,
            "BoomTile",
            ".io_interrupts_msip             (_intXbar_auto_anon_out_1)",
            ".io_interrupts_msip             (_intXbar_auto_anon_out_0)",
        )
    )
    reject(
        out,
        "BadInterrupt.lean",
        buffers_proof.certificate(out),
        {"interruptsAndPTW"},
        "type mismatch",
    )

    # Short two producer pins, leaving one consumer undriven. CIRCT
    # must reject the missing driver before the proof is emitted.
    path.write_text(mutate(
        tile,
        "BoomTile",
        ".io_lsu_ll_resp_bits_data       (_dcache_io_lsu_ll_resp_bits_data)",
        ".io_lsu_ll_resp_bits_data       (_dcache_io_lsu_resp_0_bits_data)",
    ))
    try:
        buffers_proof.certificate(out)
    except ValueError as exc:
        if "undriven observed wire" not in str(exc):
            raise
    else:
        raise AssertionError("accepted broken long-latency data wiring")

    # Each legal rewire below must fail a different Lean identity.
    for before, after in [
        (
            ".io_dmem_ll_resp_bits_data      (_dcache_io_lsu_ll_resp_bits_data)",
            ".io_dmem_ll_resp_bits_data      (_dcache_io_lsu_resp_0_bits_data)",
        ),
        (
            "(_lsu_io_dmem_s1_kill_0),\n    .io_lsu_",
            "(_lsu_io_dmem_req_valid),\n    .io_lsu_",
        ),
        (
            ".io_lsu_iresp_0_bits_data       (_lsu_io_core_iresp_0_bits_data)",
            ".io_lsu_iresp_0_bits_data       (_lsu_io_core_fresp_0_bits_data)",
        ),
        (
            "TLBuffer_a32d128s4k4z4c buffer (\n    .clock                   (clock),",
            "TLBuffer_a32d128s4k4z4c buffer (\n    .clock                   (reset),",
        ),
        (
            ".auto_in_a_valid         (_tlMasterXbar_auto_anon_out_a_valid)",
            ".auto_in_a_valid         (_tlMasterXbar_auto_anon_out_c_valid)",
        ),
        (
            ".auto_in_a_valid         (_frontend_auto_icache_master_out_a_valid)",
            ".auto_in_a_valid         (~_frontend_auto_icache_master_out_a_valid)",
        ),
    ]:
        tile = mutate(tile, "BoomTile", before, after)
    path.write_text(tile)
    reject(
        out,
        "BadLinks.lean",
        buffers_proof.certificate(out),
        {
            "response_links",
            "request_links",
            "result_links",
            "timing_links",
            "buffer4_in_links",
            "fetch_in_links",
        },
        "tactic 'rfl' failed",
    )


def check(product, out):
    tile = (product / "BoomTile.sv").read_text()
    path = out / "BoomTile.sv"
    path.write_text(tile)
    generators = {
        "Load.lean": rtl.certificate,
        "LoadMiss.lean": rtl.miss,
        "LoadLSU.lean": rtl.lsu,
    }
    for name, gen in generators.items():
        assert gen(out) == (product / name).read_text(), name
    check_links(product, out, tile)
    # The constant fault removes the register during CIRCT folding.
    # A second fault below preserves it and must fail the Lean proof.
    path.write_text(mutate(
        tile,
        "BranchKillableQueue_8",
        "uops_1_ldq_idx <= io_enq_bits_uop_ldq_idx;",
        "uops_1_ldq_idx <= 6'h0;",
    ))
    try:
        rtl.miss(out)
    except ValueError as exc:
        if "missing slice signal uops_1_ldq_idx" not in str(exc):
            raise
    else:
        raise AssertionError("accepted removed load queue index register")
    for module, before, after in [
        (
            "LSU",
            "_GEN_674[_logic_1_io_found_idx]",
            "_GEN_674[5'h0]",
        ),
        (
            "LSU",
            "addr_matches_0_22 & stq_data_22_valid",
            "addr_matches_0_22 & stq_data_23_valid",
        ),
        ("ram_4x65", "Memory[W0_addr] <= W0_data;", "Memory[~W0_addr] <= W0_data;"),
        (
            "BoomNonBlockingDCache",
            ".io_in_2_bits_req_0_addr (io_lsu_req_bits_0_bits_addr[11:0])",
            ".io_in_2_bits_req_0_addr (io_lsu_req_bits_0_bits_addr[12:1])",
        ),
        (
            "BoomNonBlockingDCache",
            "s2_req_0_uop_mem_signed & io_lsu_resp_0_bits_data_zeroed_2[7]",
            "s2_req_0_uop_mem_signed & io_lsu_resp_0_bits_data_zeroed_2[6]",
        ),
        (
            "BoomMSHR",
            "data_word[63:32] : data_word[31:0]",
            "data_word[31:0] : data_word[63:32]",
        ),
        ("Arbiter5_BoomDCacheResp", "? io_in_2_bits_data", "? ~io_in_2_bits_data"),
        (
            "BranchKillableQueue_8",
            "uops_1_ldq_idx <= io_enq_bits_uop_ldq_idx;",
            "uops_1_ldq_idx <= ~io_enq_bits_uop_ldq_idx;",
        ),
        (
            "BoomMSHRFile",
            "_mshr_io_mem_ack_valid_T = io_mem_grant_bits_source == 3'h5",
            "_mshr_io_mem_ack_valid_T = io_mem_grant_bits_source == 3'h6",
        ),
        (
            "ForwardingAgeLogic",
            "io_matches[13] & io_youngest > 5'hD",
            "io_matches[13] & io_youngest > 5'hC",
        ),
        (
            "LSU",
            "io_dmem_resp_0_valid ? io_dmem_resp_0_bits_data : io_dmem_ll_resp_bits_data",
            "io_dmem_resp_0_valid ? io_dmem_ll_resp_bits_data : io_dmem_resp_0_bits_data",
        ),
    ]:
        tile = mutate(tile, module, before, after)
    path.write_text(tile)
    faults = {
        "Load.lean": {"arbitration", "format_full"},
        "LoadMiss.lean": {"from_line", "winner", "entry", "device_step", "payload_step"},
        "LoadLSU.lean": {"priority", "writeback", "match_inputs", "store_selection"},
    }
    with ThreadPoolExecutor(max_workers=3) as pool:

        def original(name):
            lean(out, name, (product / name).read_text(), module=True)

        data = pool.submit(original, "Data.lean")
        contract = pool.submit(original, "RVFI.lean")

        def refill():
            data.result()
            original("Refill.lean")

        ref = pool.submit(refill)
        changed = {name: gen(out) for name, gen in generators.items()}
        data.result()
        contract.result()
        # The mutation of Load.lean must not invalidate dependent modules'
        # input certificates. All imports use the original .olean files.
        original("Load.lean")
        ref.result()
        tests = [
            pool.submit(reject, out, name, code, faults[name])
            for name, code in changed.items()
        ]
        for test in tests:
            test.result()
    print(
        "PASS BOOM load data, queue, source 5, LSU writeback, tile links and twenty RTL mutations"
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(
            Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64",
            Path(tmp),
        )
