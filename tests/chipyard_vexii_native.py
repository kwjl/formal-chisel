#!/usr/bin/env python3
"""Check Vexii source elaboration. Optionally run a live SpinalHDL reference."""

import argparse
import copy
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import native_system as system
import vexii_native as native


def compare(work, rtl):
    """Drive a Spinal twin from the same TileLink inputs and check both harts."""
    names = set(re.findall(r"^module (\w+)", rtl, re.M))
    oracle = re.sub(r"^(module |  )(\w+)\b", lambda m: m[1] + ("Ref_" if m[2] in names else "") + m[2],
                    rtl, flags=re.M)
    (work / "Reference.sv").write_text(oracle)
    wires, checks = [], []
    ports = {"clk": "clock", "reset": "reset", "hartId": "{22'b0, auto_hartid_in}",
             "msi_flag": "auto_int_local_in_1_0", "mti_flag": "auto_int_local_in_1_1",
             "mei_flag": "auto_int_local_in_2_0", "sei_flag": "1'b0"}
    header = rtl.split("module VexiiRiscvTilelink (", 1)[1].split(");", 1)[0]
    for side, width, pin in re.findall(r"(input|output) +wire +(\[\d+:0\])? *(mem_node_bus_\w+)", header):
        field = pin.removeprefix("mem_node_bus_").replace("payload", "bits")
        net = "auto_buffer_out_" + field
        ch = field[0]
        if side == "input":
            ports[pin] = net
            continue
        ref = "expected_" + field
        ports[pin] = ref
        wires.append(f"wire {width} {ref};")
        enabled = "1'b1" if field.endswith("_valid") else f"auto_buffer_out_{ch}_valid"
        if field.endswith("_data"):
            enabled += " && " + ("expected_a_bits_opcode < 2" if ch == "a" else "expected_c_bits_opcode[0]")
        if field == "a_bits_mask":
            ref = "(expected_a_bits_opcode >= 6 ? 16'hffff : expected_a_bits_mask)"
        if field == "c_bits_address":
            ref = "(expected_c_bits_address & 32'hffffffc0)"
        checks.append(f'if ({enabled} && {net} !== {ref}) $fatal(1, "%m {field} differs at %0t", $time);')
    if len(ports) != 46:
        raise AssertionError(f"Incomplete reference port map {len(ports)}")
    tile = work / "VexiiTile.sv"
    before, after = tile.read_text().split("module VexiiTile(", 1)
    extra = "\n".join(wires + [system.instance("Ref_VexiiRiscvTilelink", "oracle", ports),
                              "always @(posedge clock) if (!reset) begin", *checks, "end"])
    tile.write_text(before + "module VexiiTile(" + after.replace("endmodule", extra + "\nendmodule", 1))
    subprocess.run([os.getenv("VERILATOR", "verilator"), "--binary", "-j", "6", "--timing",
                    "--top-module", "test", "-Wno-fatal", "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC",
                    "-DSYNTHESIS", "VexiiTile.sv", "Reference.sv", "NativeCoherence.sv",
                    ROOT / "tests/chipyard_coherence_boot.sv"], cwd=work, check=True)
    log = subprocess.check_output([work / "obj_dir/Vtest"], cwd=work, text=True, timeout=60)
    if "PASS handoff" not in log:
        raise AssertionError(log)
    print("Vexii native vs SpinalHDL", log.splitlines()[0])


def test(out, oracle):
    work = out / "tile"
    client, bus = system.compile_vexii(work, out, ["vexii"] * 2)
    (out / "tiles.svh").write_text(system.coherent(out, bus, {"vexii": client}))
    if (client["probeSource"], client["endSourceId"]) != (8, 15):
        raise AssertionError("Unexpected Vexii source ranges")
    bad = copy.deepcopy(bus)
    bad["edges"][1]["probeSource"] = 0
    for check in (native.probe_proof, system.manager):
        try:
            check(bad)
        except ValueError:
            continue
        raise AssertionError("Misrouted probe accepted")

    # Change a manager capability. It must reach the live Chisel program,
    # change the hardware, and preserve the rest of the memory map.
    changed = copy.deepcopy(bus["regions"])
    changed[-1]["executable"] = True
    a = (work / "VexiiPma.scala").read_text()
    b = native.pma(changed)
    if a == b or system.generate(out / "old", "VexiiPma", a) == system.generate(out / "new", "VexiiPma", b):
        raise AssertionError("PMA generator ignored the executable bit")
    print("PASS Vexii probe routing and PMA source mutation")

    if oracle:
        import vexii
        args = vexii.command()
        for r in bus["regions"]:
            args.extend(["--region", f"base={r['base']:X},size={r['mask']+1:X},"
                        f"main={int(r['kind']=='TRACKED')},exe={int(r['executable'])}"])
        vexii.generate(out / "ref", args)
        compare(out, (out / "ref/VexiiRiscvTilelink.v").read_text())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", action="store_true", help="build SpinalHDL and compare using Verilator")
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp), parser.parse_args().oracle)
