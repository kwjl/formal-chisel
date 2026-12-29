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
import load_proof as rtl

from build import lean


def mutate(sv, module, before, after):
    start = sv.index("\nmodule " + module + "(")
    end = sv.index("\nendmodule", start)
    if sv.count(before, start, end) != 1:
        raise AssertionError(f"stale {module} mutation at {before}")
    return sv[:start] + sv[start:end].replace(before, after) + sv[end:]


def reject(out, name, code, expected):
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
    lines = re.findall(re.escape(name) + r":(\d+):\d+: error: .*counterexample", text)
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
    for module, before, after, why in [
        (
            "BoomTile",
            ".io_lsu_ll_resp_bits_data       (_dcache_io_lsu_ll_resp_bits_data)",
            ".io_lsu_ll_resp_bits_data       (_dcache_io_lsu_resp_0_bits_data)",
            "expected .io_lsu_ll_resp_bits_data",
        ),
        (
            "LSU",
            "_GEN_674[_logic_1_io_found_idx]",
            "_GEN_674[5'h0]",
            "unexpected store forwarding data selector",
        ),
        (
            "LSU",
            "addr_matches_0_22 & stq_data_22_valid",
            "addr_matches_0_22 & stq_data_23_valid",
            "unexpected store forwarding match ordering",
        ),
    ]:
        path.write_text(mutate(tile, module, before, after))
        try:
            rtl.lsu(out)
        except ValueError as exc:
            if why not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted broken wiring {before}")
    for module, before, after in [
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
            "uops_1_ldq_idx <= 6'h0;",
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
        "LoadMiss.lean": {"from_line", "winner", "entry", "device_step"},
        "LoadLSU.lean": {"priority", "writeback"},
    }
    with ThreadPoolExecutor(max_workers=3) as pool:

        def original(name):
            lean(out, name, (product / name).read_text(), module=True)

        data, permission = (
            pool.submit(original, k + ".lean") for k in ("Data", "Permission")
        )

        def refill():
            data.result()
            original("Refill.lean")

        ref = pool.submit(refill)
        changed = {name: gen(out) for name, gen in generators.items()}
        data.result()
        permission.result()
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
        "PASS BOOM load data, queue, source 5, LSU writeback and eleven RTL mutations"
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(
            Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64",
            Path(tmp),
        )
