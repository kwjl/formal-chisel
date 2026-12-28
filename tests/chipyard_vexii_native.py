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


def compare_components(work, rtl):
    """Run randomized lockstep tests for the interpreted Spinal components."""
    wanted = {"WidthAdapter", "Arbiter", "ContextAsyncBufferFull", "DivRadix", "FpuSqrt"}
    wanted.update(re.findall(r"^module (Stream\w+)", rtl, re.M))
    if len(wanted) != 16:
        raise AssertionError(wanted)
    refs = {}
    tile = work / "tile"
    for name in sorted(wanted):
        ref = re.search(r"^module " + name + r"\s*\(.*?^endmodule", rtl, re.S | re.M)[0]
        refs[name] = re.sub(
            r"^(module |  )(\w+)\b",
            lambda m: m[1] + ("Ref_" if m[2] in wanted else "") + m[2],
            ref,
            flags=re.M,
        )
    for name in sorted(wanted):
        # A public top preserves all outputs, including ports that the CPU
        # specialization would tie off and CIRCT would otherwise remove.
        units = work / ("unit-" + name)
        units.mkdir(exist_ok=True)
        for key in wanted:
            path = units / (key + ".nch")
            if not path.exists():
                path.symlink_to(tile / path.name)
        (units / "Main.nch").write_text(
            f"top {name}\n" + "".join(f"include {key}\n" for key in sorted(wanted))
        )
        (units / "Bundles.nch").write_text("")
        (units / "annotations.json").write_text("[]")
        events = units / "test.fcb"
        subprocess.run([native.TOOLS / "chisel", units, events], cwd=units, check=True)
        subprocess.run([native.TOOLS / "direct", events, "icarus"], cwd=units, check=True)
        ref = refs[name]
        body = ["module test;", "reg clk=0, reset=1;", "always #5 clk = ~clk;"]
        dut, gold, drive, check = [], [], [], []
        header = ref.split(");", 1)[0]
        for side, kind, width, key in re.findall(
            r"(input|output)\s+(wire|reg)\s+(\[\d+:0\])?\s*(\w+)", header
        ):
            dut.append(f".{key}({key})")
            if side == "input":
                gold.append(dut[-1])
                if key in ("clk", "reset"):
                    continue
                body.append(f"reg {width} {key};")
                value = (
                    "($urandom % 256 == 0)"
                    if key.endswith("flush")
                    else "{$urandom,$urandom,$urandom,$urandom}"
                )
                drive.append(f"{key} = {value};")
            else:
                gold.append(f".{key}(ref_{key})")
                body.append(f"wire {width} {key}, ref_{key};")
                valid = key.split("_payload_")[0] + "_valid" if "_payload_" in key else "1'b1"
                # Only the uncached MMIO client drives data and mask. Spinal
                # leaves both unspecified for the other two source ranges.
                if name == "Arbiter" and key in (
                    "io_down_a_payload_data",
                    "io_down_a_payload_mask",
                    "io_down_a_payload_corrupt",
                ):
                    valid += " && io_down_a_payload_source[3:2] == 1"
                check.append(
                    f'if ({valid} && ({key} !== ref_{key})) $fatal(1,"{name}.{key} %h != %h at %t",{key},ref_{key},$time);'
                )
        body += [
            f"{name} dut(" + ",".join(dut) + ");",
            f"Ref_{name} gold(" + ",".join(gold) + ");",
            "always @(negedge clk) begin",
            "if (!reset) begin",
            *check,
            "end",
            *drive,
            "end",
        ]
        if name in ("DivRadix", "FpuSqrt"):
            port = "io_rsp" if name == "DivRadix" else "io_output"
            body += [
                "integer count=0;",
                f"always @(posedge clk) if (!reset && {port}_valid && {port}_ready) count <= count+1;",
                'final if (count < 10) $fatal(1,"insufficient arithmetic coverage");',
            ]
        body += ["initial begin #32 reset=0; #40960; $finish; end", "endmodule"]
        (units / "units.sv").write_text("\n".join([*refs.values(), *body]))
        subprocess.run(
            [
                "iverilog",
                "-g2012",
                "-DSYNTHESIS",
                "-s",
                "test",
                "-o",
                "units",
                "-f",
                "filelist.f",
                "units.sv",
            ],
            cwd=units,
            check=True,
        )
        subprocess.run(["vvp", "units"], cwd=units, check=True, timeout=60)
    print(f"PASS {len(wanted)} Spinal components, 4096 cycles each")


def compare(work, rtl):
    """Drive a Spinal twin from the same TileLink inputs and check both harts."""
    compare_components(work, rtl)
    names = set(re.findall(r"^module (\w+)", rtl, re.M))
    oracle = re.sub(
        r"^(module |  )(\w+)\b", lambda m: m[1] + ("Ref_" if m[2] in names else "") + m[2], rtl, flags=re.M
    )
    (work / "Reference.sv").write_text(oracle)
    wires, checks = [], []
    ports = {
        "clk": "clock",
        "reset": "reset",
        "hartId": "{22'b0, auto_hartid_in}",
        "msi_flag": "auto_int_local_in_1_0",
        "mti_flag": "auto_int_local_in_1_1",
        "mei_flag": "auto_int_local_in_2_0",
        "sei_flag": "1'b0",
    }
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
    extra = "\n".join(
        wires
        + [
            system.instance("Ref_VexiiRiscvTilelink", "oracle", ports),
            "always @(posedge clock) if (!reset) begin",
            *checks,
            "end",
        ]
    )
    tile.write_text(before + "module VexiiTile(" + after.replace("endmodule", extra + "\nendmodule", 1))
    subprocess.run(
        [
            os.getenv("VERILATOR", "verilator"),
            "--binary",
            "-j",
            "6",
            "--timing",
            "--top-module",
            "test",
            "-Wno-fatal",
            "-Wno-WIDTHEXPAND",
            "-Wno-WIDTHTRUNC",
            "-DSYNTHESIS",
            "VexiiTile.sv",
            "Reference.sv",
            "NativeCoherence.sv",
            ROOT / "tests/chipyard_coherence_boot.sv",
        ],
        cwd=work,
        check=True,
    )
    log = subprocess.check_output([work / "obj_dir/Vtest"], cwd=work, text=True, timeout=60)
    if "PASS handoff" not in log:
        raise AssertionError(log)
    print("Vexii native vs SpinalHDL", log.splitlines()[0])


def mutate(work, bus):
    """Change live Scala code with no changes to native component definitions."""
    from vexii_native.components import arithmetic, fifo
    from vexii_native.spinal import lex

    for key, value in (("offset", 0), ("count", 8), ("width", 2), ("coherent", True)):
        broken = copy.deepcopy(bus)
        broken["vexiiClients"][1][key] = value
        try:
            native.probe_proof(broken)
        except ValueError:
            continue
        raise AssertionError(f"Accepted invalid client {key}")

    src = native.source(*native.VEXII) / "src/main/scala/vexiiriscv"
    lib = native.source(*native.SPINAL) / "lib/src/main/scala/spinal/lib"
    root = work / "mutated"
    root.mkdir()
    (root / "misc").mkdir()
    for path in ("Param.scala", "execute"):
        (root / path).symlink_to(src / path)
    div = (src / "misc/DivRadix.scala").read_text()
    path = root / "misc/DivRadix.scala"
    opts = {"xlen": "64", "with-rvd": ""}

    def lower(directory, name):
        (directory / "Main.nch").write_text(f"top {name}\ninclude {name}\n")
        (directory / "Bundles.nch").write_text("")
        (directory / "annotations.json").write_text("[]")
        events = directory / "unit.fcb"
        subprocess.run([native.TOOLS / "chisel", directory, events], cwd=directory, check=True)
        subprocess.run([native.TOOLS / "direct", events, "fast"], cwd=directory, check=True)
        return (directory / (name + ".sv")).read_bytes()

    path.write_text(div)
    arithmetic(root, root, opts)
    baseline = lower(root, "DivRadix")
    path.write_text(div.replace("counter := counter + 1", "counter := counter + 2", 1))
    arithmetic(root, root, opts)
    if lower(root, "DivRadix") == baseline:
        raise AssertionError("Spinal arithmetic change ignored")
    stream = (lib / "Stream.scala").read_text()
    fifo(root, lex(stream), "StreamFifo", {"tag": 3, "body": 13}, 4, 1)
    baseline = lower(root, "StreamFifo")
    fifo(
        root,
        lex(stream.replace("push := push + 1", "push := push + 2")),
        "StreamFifo",
        {"tag": 3, "body": 13},
        4,
        1,
    )
    if lower(root, "StreamFifo") == baseline:
        raise AssertionError("Spinal FIFO change ignored")
    predictor = root / "prediction/GSharePlugin.scala"
    predictor.parent.mkdir()
    scala = (src / "prediction/GSharePlugin.scala").read_text()
    predictor.write_text(scala)
    plugin = {"with-gshare": "", "with-boot-mem-init": "", "with-rvc": "", "decoders": "2"}
    native.predictor.generate(root, root, plugin)
    baseline = lower(root, "GSharePlugin")
    predictor.write_text(scala.replace(".reversed ^ U(history)", ".reversed | U(history)"))
    native.predictor.generate(root, root, plugin)
    if lower(root, "GSharePlugin") == baseline:
        raise AssertionError("GShare hash change ignored")
    path.write_text(div.replace("counter := counter + 1", "counter := Unsupported(counter)", 1))
    try:
        arithmetic(root, root, opts)
    except ValueError as ex:
        if "Unsupported" not in str(ex):
            raise
    else:
        raise AssertionError("Unknown active Scala call silently accepted")
    print("PASS Vexii client routing, upstream Scala mutations and unsupported operation rejection")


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

    mutate(work, bus)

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
            args.extend(
                [
                    "--region",
                    f"base={r['base']:X},size={r['mask'] + 1:X},"
                    f"main={int(r['kind'] == 'TRACKED')},exe={int(r['executable'])}",
                ]
            )
        vexii.generate(out / "ref", args)
        compare(out, (out / "ref/VexiiRiscvTilelink.v").read_text())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--oracle", action="store_true", help="build SpinalHDL and compare using Icarus and Verilator"
    )
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp), parser.parse_args().oracle)
