"""Exercise the linked LSU kill and tag pipeline against bad BOOM wiring."""

import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from tag_proof import modules

from build import lean


def edit(tile, name, before, after):
    start = tile.index("\nmodule " + name + "(")
    end = tile.index("\nendmodule", start)
    if name == "BoomMSHRFile":
        start = tile.index("  BoomMSHR mshrs_2 (", start, end)
        end = tile.index("  );", start, end)
    if tile.count(before, start, end) != 1:
        raise AssertionError("stale tag mutation " + before)
    return tile[:start] + tile[start:end].replace(before, after) + tile[end:]


def test(product, out):
    tile = (product / "BoomTile.sv").read_text()
    path = out / "BoomTile.sv"
    path.write_text(tile)
    for name, src in modules(out).items():
        assert (product / name).read_text() == src, f"stale product {name}"
    dc = "BoomNonBlockingDCache"
    # The tile-level LSU kill rewire is covered by load_proof.check_links.
    bad_pin = edit(tile, "BoomMSHRFile", "(io_req_0_bits_tag_match),", "(io_req_0_valid),")
    path.write_text(bad_pin)
    try:
        modules(out)
    except ValueError as err:
        if "undeclared slice register" not in str(err):
            raise
    else:
        raise AssertionError("accepted incorrect tag match pin")
    faults = {
        "request_valid": (
            "LSU",
            "io_dmem_req_valid = dmem_req_0_valid;",
            "io_dmem_req_valid = ~dmem_req_0_valid;",
        ),
        "request_ready": (
            dc,
            "io_lsu_req_ready = io_lsu_req_ready_0;",
            "io_lsu_req_ready = ~io_lsu_req_ready_0;",
        ),
        "all_lanes": (
            "BoomMSHRFile",
            "(io_req_0_bits_tag_match),",
            "(~io_req_0_bits_tag_match),",
        ),
        "kill_free": ("LSU", "REG_26 <= _GEN_916;", "REG_26 <= ~_GEN_916;"),
        "probe_valid": (
            dc,
            "s1_valid_REG & ~io_lsu_s1_kill_0",
            "s1_valid_REG & io_lsu_s1_kill_0",
        ),
        "tag": (
            dc,
            "s2_tag_match_0 = |s2_tag_match_way_0;",
            "s2_tag_match_0 = ~|s2_tag_match_way_0;",
        ),
    }
    for change in faults.values():
        tile = edit(tile, *change)
    path.write_text(tile)
    source = modules(out)["TagBits.lean"]

    def build(name):
        lean(out, name, (product / name).read_text(), module=True)

    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs = [
            pool.submit(build, key + ".lean") for key in ("Permission", "HazardBits")
        ]
        build("ProbeBase.lean")
        build("ProbeUnit.lean")
        for job in jobs:
            job.result()

    bad = out / "TagBits.lean"
    # The ready-low proof now closes by simplification. Its corrupted
    # form leaves an open goal. Independently check a concrete failing
    # input against the actual translated function in the same Lean run.
    bad.write_text(
        source + "\nexample : NativeSystem.Tag.killHW 0 0 0 (1 <<< 43) = 1 := by decide\n"
    )
    binary = ROOT / ".tools/lean/bin/lean"
    result = subprocess.run(
        [
            os.environ.get("LEAN") or (binary if binary.exists() else "lean"),
            "-DwarningAsError=true",
            bad,
        ],
        env=dict(os.environ, LEAN_PATH=str(out)),
        text=True,
        capture_output=True,
        timeout=90,
        check=False,
    )
    text = result.stdout + result.stderr
    found = set()
    for n in re.findall(r"TagBits.lean:(\d+):\d+: error: .*counterexample", text):
        prefix = "\n".join(source.splitlines()[: int(n)])
        found.add(re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1])
    for n in re.findall(r"TagBits.lean:(\d+):\d+: error: unsolved goals", text):
        prefix = "\n".join(source.splitlines()[: int(n)])
        if re.findall(r"^theorem (\w+)", prefix, re.MULTILINE)[-1] == "kill_free":
            found.add("kill_free")
    if (
        result.returncode != 1
        or found != set(faults)
        or text.count("error:") != len(found)
    ):
        raise AssertionError(f"expected {set(faults)}, got {found}\n{text[:1500]}")


if __name__ == "__main__":
    product = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "build/products/boom64"
    with tempfile.TemporaryDirectory() as work:
        test(product, Path(work))
    print("PASS BOOM synchronous tag sampling, LSU kill and seven RTL mutations")
