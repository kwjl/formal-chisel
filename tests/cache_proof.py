#!/usr/bin/env python3
"""Check Lean against cold-built shared cache RTL and semantic mutations."""

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHIPYARD = ROOT / "cold/chipyard"
sys.path.insert(0, str(CHIPYARD))

from fabric_proof import cache_obligation as certificate
from native_system import TOOLS, contents


def generate(out, rows, ram_bits, device=False):
    # A small deterministic ROM keeps the native platform's IO and all
    # device muxes present while eliminating any dependency on CPU builds.
    out.mkdir()
    rom = out / "boot-words.bin"
    rom.write_bytes(bytes(range(240)))
    events = out / "events.fcb"
    args = [
        f"--sequence=bootWords={rom}",
        f"cacheLines={rows}",
        f"ramLo={ram_bits}",
        f"ramPrefix={1 << (31 - ram_bits)}",
        "romLo=16",
        "romPrefix=1",
        "clintLo=16",
        "clintPrefix=512",
        "plicLo=26",
        "plicPrefix=3",
    ]
    if device:
        args.append("peripheralPage=65536")
    subprocess.run(
        [
            TOOLS / "chisel",
            "--generate",
            events,
            "NativePlatform",
            CHIPYARD / "NativePlatform.scala",
            *args,
        ],
        check=True,
    )
    subprocess.run([TOOLS / "direct", events, "fast"], cwd=out, check=True)
    (out / "fabric.json").write_text(
        json.dumps({"cacheLines": rows, "regions": [{"base": 1 << 31, "mask": (1 << ram_bits) - 1}]})
    )
    return contents(out)


def check(out, rtl, theorem=None):
    (out / "NativePlatform.sv").write_text(rtl)
    code = certificate(out)
    path = out / "Cache.lean"
    path.write_text(code)
    local = ROOT / ".tools/lean/bin/lean"
    result = subprocess.run(
        [
            os.getenv("LEAN") or (str(local) if local.is_file() else "lean"),
            "-DwarningAsError=true",
            path,
        ],
        text=True,
        capture_output=True,
        check=False,
        timeout=90,
    )
    if not theorem and result.returncode == 0:
        return
    log = result.stdout + result.stderr
    for line in re.findall(r"Cache.lean:(\d+):\d+: error: .*counterexample", log):
        prefix = "\n".join(code.splitlines()[: int(line)])
        if (
            result.returncode == 1
            and re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1] == theorem
        ):
            return
    raise AssertionError(
        f"unexpected Lean result, expected rejection in {theorem!r}\n{log}"
    )


def test(folder):
    for rows, bits in ((16, 20), (4096, 30), (1024, 28)):
        out = folder / str(rows)
        original = generate(out, rows, bits, device=(rows == 4096))
        check(out, original)
    for before, after, theorem in (
        (
            "io_refill_address[31:4] == io_address[31:4]",
            "io_refill_address[31:4] != io_address[31:4]",
            "transition",
        ),
        ("_GEN_7 & _GEN_6", "_GEN_7 & ~_GEN_6", "transition"),
        (
            "{io_refill_address[31:14], io_mem_rdata}",
            "{io_address[31:14], io_mem_rdata}",
            "transition",
        ),
        ("_GEN_6 ? _lines_ext_R0_data", "~_GEN_6 ? _lines_ext_R0_data", "access"),
        ("_GEN_3 | ~_GEN_6", "_GEN_3 & ~_GEN_6", "access"),
        ("io_address[31:28] == 4'h8", "io_address[31:28] == 4'h9", "access"),
    ):
        if original.count(before) != 1:
            raise AssertionError(f"stale cache mutation {before!r}")
        check(out, original.replace(before, after), theorem)
    # A consistent but incorrect pair of RAM and bitmap read addresses
    # must fail the hardware-to-specification index lemma independently.
    shifted = original.replace(".R0_addr (io_address[13:4])", ".R0_addr (io_address[14:5])")
    shifted = shifted.replace("present >> _GEN_4", "present >> {1014'h0, io_address[14:5]}")
    check(out, shifted, "read_index")
    for before, after in (
        ("Memory[W0_addr] <=", "Memory[R0_addr] <="),
        ("present >> _GEN_4", "present << _GEN_4"),
        ("endmodule", "always @(posedge clock) present <= 0; endmodule"),
    ):
        head, sep, tail = original.rpartition(before)
        if not sep:
            raise AssertionError(f"stale cache wiring mutation {before!r}")
        mutant = head + after + tail
        (out / "NativePlatform.sv").write_text(mutant)
        try:
            certificate(out)
        except ValueError:
            continue
        raise AssertionError(f"accepted unsupported cache wiring {after!r}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp))
    print(
        "PASS NativePlatform cache RTL, 16/1024/4096 rows, optional MMIO, seven semantic mutations"
    )
