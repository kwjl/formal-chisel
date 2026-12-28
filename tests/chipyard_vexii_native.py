#!/usr/bin/env python3
"""Check Vexii source elaboration. Optionally run a live SpinalHDL reference."""

import argparse
import copy
import json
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
    wanted.update(re.findall(r"^module (Stream\w+)", rtl, re.MULTILINE))
    if len(wanted) != 16:
        raise AssertionError(wanted)
    refs = {}
    tile = work / "tile"
    for name in sorted(wanted):
        ref = re.search(r"^module " + name + r"\s*\(.*?^endmodule", rtl, re.DOTALL | re.MULTILINE)[0]
        refs[name] = re.sub(
            r"^(module |  )(\w+)\b",
            lambda m: m[1] + ("Ref_" if m[2] in wanted else "") + m[2],
            ref,
            flags=re.MULTILINE,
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


def cone(decl, drivers, outputs, inputs):
    nodes = set(inputs)
    todo = list(outputs)
    logic = set()
    while todo:
        node = todo.pop()
        if node in nodes:
            continue
        nodes.add(node)
        body = drivers[node]
        logic.add(body)
        todo.extend(k for k in re.findall(r"\b\w+\b", body) if k in decl and k not in nodes)
    return nodes, logic


def compare_decode(work, lane, cpu, decl, drivers, aliases):
    """Compare active instruction decode on both layers of the Scala lane."""
    regs = {}
    for name, ref in aliases.items():
        # The first-stage wire is fed by a register. Sample its D input.
        reg = re.fullmatch(r"  assign \w+ = (\w+);", drivers[ref])[1]
        d = re.search(rf"^ +{reg} <= (.*?);", cpu, re.MULTILINE | re.DOTALL)[1]
        drivers[reg] = f"  assign {reg} = {d};"
        decl[reg] = decl[reg].replace("reg ", "wire ")
        regs[name] = reg
    refs = {}
    for ref, port in re.findall(r"^  (\w+) := idecode0\.(\w+)$", lane, re.MULTILINE):
        layer = "early" if "early0" in ref else "late" if "late0" in ref else ""
        refs[layer, port] = regs.get(port, ref)
    bits = "execute_lane0_logic_decoding_decodingBits"
    nodes, logic = cone(decl, drivers, refs.values(), {bits, "execute_ctrl0_down_TRAP_lane0"})
    lines = ["module DecodeCheck;", "integer i;"]
    lines.extend(decl[k].replace("wire", "reg") if k == bits else decl[k] for k in sorted(nodes))
    lines.extend(sorted(logic))
    lines.append("assign execute_ctrl0_down_TRAP_lane0=0;")
    wires = [f".instruction({bits}[31:0])", f".layer({bits}[32])"]
    controls = (work / "tile/IntegerDecode.nch").read_text()
    ports = dict(re.findall(r"^  output (\w+): U(\d+)", controls, re.MULTILINE))
    if set(ports) != {k for _, k in refs}:
        raise AssertionError("Not all decoder ports were tested")
    for k, width in ports.items():
        lines.append(f"wire [{int(width) - 1}:0] dut_{k};")
        wires.append(f".{k}(dut_{k})")
    lines.append("IntegerDecode dut(" + ",".join(wires) + ");")
    lines.append("task automatic check(input [32:0] op); begin")
    lines.append(f"{bits}=op; #1;")
    for (layer, key), ref in refs.items():
        if key.endswith("_SEL"):
            condition = "1"
        else:
            unit = key.split("_")[0]
            condition = " || ".join(f"dut_{k}_{unit}_SEL" for k in ([layer] if layer else ["early", "late"]))
            if key == "ZbbCount_FLIP":
                condition = "(" + condition + ") && dut_ZbbCount_MASK"
        lines.append(
            f'if (({condition}) && dut_{key} !== {ref}) $fatal(1,"opcode %h {key} %h expected %h",op,dut_{key},{ref});'
        )
    lines.append("end endtask\ninitial begin for(i=0; i<32; i=i+1) begin")
    rows = json.loads((work / "fabric.json").read_text())["integerOpcodes"]
    if len(rows) != 81 or len({name for name, _, _ in rows}) != 73:
        raise AssertionError("Incomplete decoder table")
    for _, mask, data in rows:
        lines.append(f"check({{i[0],(($random & ~32'd{mask}) | 32'd{data})}});")
    lines.append('end $display("PASS 81 integer masks on both layers"); end endmodule')
    (work / "opcodes.sv").write_text("\n".join(lines) + "\n")
    subprocess.run(
        [
            "iverilog",
            "-g2012",
            "-s",
            "DecodeCheck",
            "-o",
            "opcodes",
            "opcodes.sv",
            work / "tile/IntegerDecode.sv",
        ],
        cwd=work,
        check=True,
    )
    subprocess.run(["vvp", "opcodes"], cwd=work, check=True, timeout=45)


def compare_areas(work, lane, decl, drivers):
    """Check the command/priority matrix, held grants and AMO word operations."""
    components = {
        "atomic": "AtomicAlu",
        "cacheArb0": "RefillArbiter",
        "cacheArb1": "VictimArbiter",
        "cacheArb2": "WriteArbiter",
        "early0_src": "StoreSources",
        "late0_src": "Sources",
        "early0_math": "AddSub",
    }
    tb = ["module CacheCheck; reg clk, reset, unlock; integer i;"]
    checks = []
    sampled = []
    touched = set()
    logic = set()
    locks = []
    for inst, component in components.items():
        inputs = dict(re.findall(rf"^  {inst}\.(\w+) := (\w+)$", lane, re.MULTILINE))
        inputs.pop("clk")
        inputs.pop("reset")
        if inst.endswith(("_math", "_src")):
            outputs = {k: v for v, k in re.findall(rf"^  (\w+) := {inst}\.(\w+)$", lane, re.MULTILINE)}
            if len(outputs) != 2:
                raise AssertionError("Missing SrcPlugin outputs")
            wires = []
        elif inst == "atomic":
            outputs = {"data": "LsuPlugin_logic_onCtrl_rva_alu_result"}
            wires = []
        else:
            outputs = {k: v for v, k in re.findall(rf"^  (\w+) := {inst}\.(out_\w+)$", lane, re.MULTILINE)}
            if len(outputs) != 3:
                raise AssertionError("Missing priority area outputs")
            lock = outputs["out_oh"].removesuffix("_oh") + "_lock"
            locks.append(lock)
            wires = [".clk(clk)", ".reset(reset)", ".releaseLock(unlock)"]
            tb.append(
                f"always @(posedge clk or posedge reset) if(reset || unlock) {lock} <= 0; else {lock} <= {outputs['out_oh']};"
            )
        ids, body = cone(decl, drivers, outputs.values(), set(inputs.values()) | set(locks))
        touched.update(ids)
        logic.update(body)
        for key, ref in inputs.items():
            sampled.append(ref)
            wires.append(f".{key}({ref})")
        for key, ref in outputs.items():
            checks.append(f'if ({inst}_dut.{key} !== {ref}) $fatal(1,"{inst} {key} at cycle %d",i);')
        tb.append(f"{component} {inst}_dut(" + ",".join(wires) + ");")
    decls = [decl[k].replace("wire", "reg") if k in sampled else decl[k] for k in sorted(touched)]
    tb[1:1] = decls + sorted(logic)
    tb.append("initial begin clk=0; reset=0; #1; reset=1; #1; reset=0; for(i=0;i<4096;i=i+1) begin")
    tb.extend(f"{v}={{$random,$random}};" for v in sorted(set(sampled)))
    tb.append("execute_ctrl2_down_late0_SrcPlugin_logic_SRC2_CTRL_lane0=i%3; unlock=$random; #1;")
    tb.extend(checks)
    tb.append(
        'clk=1; #1; clk=0; end $display("PASS 4096 operand, atomic ALU and cache grant vectors"); end endmodule'
    )
    (work / "lsu.sv").write_text("\n".join(tb) + "\n")
    subprocess.run(
        [
            "iverilog",
            "-g2012",
            "-s",
            "CacheCheck",
            "-o",
            "lsu",
            "lsu.sv",
            *(work / "tile" / (c + ".sv") for c in components.values()),
        ],
        cwd=work,
        check=True,
    )
    subprocess.run(["vvp", "lsu"], cwd=work, check=True, timeout=30)


def compare_integer(work, rtl):
    """Exercise the execution areas independently of the boot program."""
    cpu = re.search(r"^module VexiiRiscv\s*\(.*?^endmodule", rtl, re.MULTILINE | re.DOTALL)[0]
    lane = (work / "tile/VexiiRiscv.nch").read_text()
    inputs = dict(re.findall(r"^  early0_integer\.(\w+) := (\w+)$", lane, re.MULTILINE))
    # The Scala optimizer anonymously names controls shared across layers.
    aliases = {
        "Zba_MUX": "_zz_early0_ZbaPlugin_logic_execute_sh_1",
        "Zba_UW": "_zz_47",
        "ZbbLogic_OP": "_zz_46",
        "Zbs_INSTRUCTION": "_zz_44",
        "ZbbMinMax_MIN": "_zz_execute_ctrl1_down_early0_ZbbMinMaxPlugin_RESULT_lane0_1",
        "ZbbRotate_LEFT": "_zz_early0_ZbbRotatePlugin_logic_execute_reversed_1",
        "ZbbRotate_IS_W": "_zz_45",
        "Zbc_FLIP": "_zz_early0_ZbcPlugin_logic_wb_payload_1",
        "Zbc_SHIFT_RS2": "_zz_switch_Misc_l265_15",
        "Zbc_MASK_RS2": "_zz_switch_Misc_l265_14",
    }
    inputs.update(aliases)
    outputs = dict(re.findall(r"^  (\w+) := early0_integer\.(\w+)$", lane, re.MULTILINE))
    cpu = re.sub(r"\(\*.*?\*\) | /\* synthesis .*?\*/ ", "", cpu)
    decl = {m[1]: m[0] for m in re.finditer(r"^  (?:wire|reg)\s+(?:\[[\d:]+\]\s+)?(\w+);", cpu, re.MULTILINE)}
    drivers = {}
    for m in re.finditer(
        r"^  (?:assign (\w+) = .*?;|always @\(\*\) begin\n.*?^  end$)", cpu, re.MULTILINE | re.DOTALL
    ):
        if m[1]:
            drivers[m[1]] = m[0]
        else:
            for key in re.findall(r"\b(\w+)(?:\[[^\]]+\])? = ", m[0]):
                drivers[key] = m[0]
    compare_areas(work, lane, decl, drivers)
    compare_decode(work, lane, cpu, decl, drivers, aliases)
    nodes, logic = cone(decl, drivers, outputs, set(inputs.values()) - {"clk", "reset"})
    regs = set(inputs.values())
    lines = ["module IntegerCheck;", "integer i;"]
    lines.extend(re.findall(r"^  localparam IntAluPlugin_.*;", cpu, re.MULTILINE))
    lines.extend(decl[k].replace("wire", "reg") if k in regs else decl[k] for k in sorted(nodes))
    lines.extend(sorted(logic))
    wires = []
    checks = []
    for name, key in sorted(outputs.items()):
        lines.append(f"wire {'[63:0]' if key.endswith('_payload') else ''} dut_{key};")
        wires.append(f".{key}(dut_{key})")
        checks.append(
            f'if (dut_{key} !== {name}) $fatal(1,"vector %d {key} %h expected %h",i,dut_{key},{name});'
        )
    wires.extend(f".{key}({val})" for key, val in inputs.items() if val in nodes)
    lines.append("IntegerLane dut(" + ",".join(wires) + ");")
    lines.append("initial begin for(i=0;i<2048;i=i+1) begin")
    lines.extend(f"{k}={{$random,$random}};" for k in sorted(regs & nodes))
    # muxDc selectors outside the specified cases have undefined results.
    for k in ("ZbbLogic_OP",):
        lines.append(f"{inputs[k]}=i%3;")
    lines.append(f"{{{inputs['Zbc_SHIFT_RS2']},{inputs['Zbc_MASK_RS2']}}}=i%3;")
    lines.append("#1;")
    lines.extend(checks)
    lines.append('end $display("PASS 2048 integer execution vectors"); end endmodule')
    (work / "integer.sv").write_text("\n".join(lines) + "\n")
    subprocess.run(
        [
            "iverilog",
            "-g2012",
            "-s",
            "IntegerCheck",
            "-o",
            "integer-test",
            "integer.sv",
            work / "tile/IntegerLane.sv",
        ],
        cwd=work,
        check=True,
    )
    subprocess.run(["vvp", "integer-test"], cwd=work, check=True, timeout=45)


def compare_decoder(work, rtl):
    """Extract the inlined Scala reference cone, check every compressed word."""
    key = "AlignerPlugin_logic_feeder_lanes_0_withRvc_dec"
    src = "AlignerPlugin_logic_extractors_0_ctx_instruction"
    # Spinal emits an always block for each switch, including local muxes.
    lhs = rf"(?:(?:_zz_)+)?{key}_\w+|(?:switch|when)_Rvc_l\d+\b"
    cone = re.findall(
        rf"^  (?:(?:wire|reg|assign)\s+(?:\[\d+:\d+\]\s+)?(?:{lhs}).*?;"
        rf"|always @\(\*\) begin\n    (?:case\()?(?:{lhs}).*?^  end$)",
        rtl,
        re.MULTILINE | re.DOTALL,
    )
    tb = work / "decoder.sv"
    tb.write_text(
        f"""module DecoderCheck;
  reg [15:0] {src};
  wire [31:0] inst;
  wire illegal;
  integer i;
  RvcDecompressor dut(.instruction({src}),.inst(inst),.illegal(illegal));
"""
        + "\n".join(cone)
        + f"""
  initial begin
    for(i=0; i<65536; i=i+1) begin
      {src}=i; #1;
      if(illegal !== {key}_illegal || (!illegal && inst !== {key}_inst))
        $fatal(1,"RVC %04h: %h/%b expected %h/%b", {src}, inst, illegal, {key}_inst, {key}_illegal);
    end
    $display("PASS all 65536 RVC encodings");
  end
endmodule
"""
    )
    subprocess.run(
        ["iverilog", "-g2012", "-s", "DecoderCheck", "-o", "decoder", tb, work / "tile/RvcDecompressor.sv"],
        cwd=work,
        check=True,
    )
    subprocess.run(["vvp", "decoder"], cwd=work, check=True, timeout=45)


def compare(work, rtl):
    """Drive a Spinal twin from the same TileLink inputs and check both harts."""
    compare_integer(work, rtl)
    compare_decoder(work, rtl)
    compare_components(work, rtl)
    names = set(re.findall(r"^module (\w+)", rtl, re.MULTILINE))
    oracle = re.sub(
        r"^(module |  )(\w+)\b",
        lambda m: m[1] + ("Ref_" if m[2] in names else "") + m[2],
        rtl,
        flags=re.MULTILINE,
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
    # A named stage payload needs a register at every intervening link.
    # Its source and sink remain in the plugin, never in a saved route list.
    sample = """class Path as Path {
  input clk: Clock
  input reset: U1
  output result: U7
  val execute_ctrl0_down_TEST = Wire(U7)
  execute_ctrl0_down_TEST := 9.U(7.W)
  val execute_ctrl2_down_ready = Wire(U1)
  execute_ctrl2_down_ready := 1.U(1.W)
  result := execute_ctrl2_down_TEST
}
"""
    stage = root / "misc/pipeline"
    stage.mkdir()
    for name in ("Node.scala", "CtrlLink.scala"):
        (stage / name).symlink_to(lib / "misc/pipeline" / name)
    scala = (lib / "misc/pipeline/StageLink.scala").read_text()
    (stage / "StageLink.scala").write_text(scala)
    pipeline = native.pipeline.elaborate(sample, src, root, opts)
    if pipeline.count("Reg(U7, clk)") != 2:
        raise AssertionError("Pipeline depth did not follow the consumer")
    (root / "Path.nch").write_text(pipeline)
    before = lower(root, "Path")
    (stage / "StageLink.scala").write_text(scala.replace("up.ready := down.ready", "up.ready := !down.ready"))
    (root / "Path.nch").write_text(native.pipeline.elaborate(sample, src, root, opts))
    if lower(root, "Path") == before:
        raise AssertionError("Pipeline backpressure change ignored")
    try:
        native.pipeline.elaborate(
            sample.replace("result := execute_ctrl2_down_TEST", "result := execute_ctrl2_down_ABSENT"),
            src,
            lib,
            opts,
        )
    except ValueError as err:
        if "No producer" not in str(err):
            raise
    else:
        raise AssertionError("Missing payload accepted")
    # Check both the initial decode and its late trap suppression. A bad
    # migration can incorrectly replace the conditional clear with a select.
    cpu = (work / "VexiiRiscv.nch").read_text()
    for lane in (0, 1):
        guard = re.search(
            rf"^  when \(execute_ctrl0_down_TRAP_lane{lane}\) \{{\n(.*?)^  \}}", cpu, re.DOTALL | re.MULTILINE
        )[1]
        selects = re.findall(rf"^  (\w+) := idecode{lane}\.\w+_SEL$", cpu, re.MULTILINE)
        if len(selects) != 24 or any(f"{k} := 0.U(1.W)" not in guard for k in selects):
            raise AssertionError("Integer decode must be cleared on traps")
    tree = root / "integer"
    tree.mkdir()
    (tree / "Param.scala").symlink_to(src / "Param.scala")
    for sub in ("execute", "riscv"):
        (tree / sub).mkdir()
    for name in (
        "execute/Service",
        "riscv/Const",
        "execute/IntAluPlugin",
        "execute/BarrelShifterPlugin",
        "riscv/RvZbx",
    ):
        (tree / (name + ".scala")).symlink_to(src / (name + ".scala"))
    from shutil import copyfile

    (tree / "execute/lsu").mkdir()
    for name in ("execute/SrcPlugin", "riscv/Rvi", "execute/lsu/LsuPlugin", "execute/lsu/LsuL1Plugin"):
        copyfile(src / (name + ".scala"), tree / (name + ".scala"))
    rvc = tree / "riscv/Rvc.scala"
    scala = (src / "riscv/Rvc.scala").read_text()
    rvc.write_text(scala)
    native.datapath.decompress(root, tree, opts)
    baseline = lower(root, "RvcDecompressor")
    rvc.write_text(scala.replace("i(12 downto 5) === 0", "i(12 downto 5) === 1"))
    native.datapath.decompress(root, tree, opts)
    if lower(root, "RvcDecompressor") == baseline:
        raise AssertionError("RVC illegal condition change ignored")
    zb = tree / "execute/Bitmanip.scala"
    scala = (src / "execute/Bitmanip.scala").read_text()
    zb.write_text(scala)
    config = {**opts, "with-rvZb": "", "lsu-software-prefetch": ""}
    rows = native.datapath.integer(root, tree, config)
    if rows != bus["integerOpcodes"]:
        raise AssertionError("Integer proof is not derived from the live table")
    baseline = lower(root, "IntegerLane")
    ctrl = lower(root, "IntegerDecode")
    zb.write_text(
        scala.replace("masked.reduceBalancedTree(_ ^ _)", "masked.reduceBalancedTree(_ | _)").replace(
            'OP -> B"00"', 'OP -> B"10"'
        )
    )
    native.datapath.integer(root, tree, config)
    if lower(root, "IntegerLane") == baseline or lower(root, "IntegerDecode") == ctrl:
        raise AssertionError("Bitmanip plugin change ignored")
    initial_sum = lower(root, "AddSub")
    operand = tree / "execute/SrcPlugin.scala"
    operand.write_text(
        operand.read_text().replace("carryIn(SRC1 + rs2Patched)", "carryIn(SRC1 ^ rs2Patched)")
    )
    native.datapath.integer(root, tree, config)
    if lower(root, "AddSub") == initial_sum:
        raise AssertionError("Arithmetic service edit ignored")
    config.update({"lsu-l1-refill-count": "4", "lsu-l1-writeback-count": "4"})
    native.datapath.load_store(root, tree, config)
    initial_arb = lower(root, "RefillArbiter")
    initial_atomic = lower(root, "AtomicAlu")
    l1 = tree / "execute/lsu/LsuL1Plugin.scala"
    l1.write_text(l1.read_text().replace("s.victim === 0", "s.victim === 1"))
    alu = tree / "riscv/Rvi.scala"
    alu.write_text(alu.read_text().replace("(rf ^ mem)", "(rf | mem)"))
    native.datapath.load_store(root, tree, config)
    if initial_arb == lower(root, "RefillArbiter") or initial_atomic == lower(root, "AtomicAlu"):
        raise AssertionError("LSU service edit ignored")
    path.write_text(div.replace("counter := counter + 1", "counter := Unsupported(counter)", 1))
    try:
        arithmetic(root, root, opts)
    except ValueError as ex:
        if "Unsupported" not in str(ex):
            raise
    else:
        raise AssertionError("Unknown active Scala call silently accepted")
    print("PASS Vexii client routing, upstream Scala mutations and unsupported operation rejection")


def check_decode_proof(out, rows):
    """Exercise the emitted theorem independently of the generator's overlap check."""
    local = ROOT / ".tools/lean/bin/lean"
    lean = os.getenv("LEAN") or (str(local) if local.is_file() else "lean")
    path = out / "Decode.lean"
    args = [lean, "-DwarningAsError=true", path]
    name, mask, word = rows[0]
    # A more specific pattern may overlap when it selects the same operation.
    exact = (1 << 32) - 1
    path.write_text("import Std\n" + native.decoding.proof(ROOT, [*rows, (name, exact, word)]))
    subprocess.run(args, check=True)
    for extra, expected in (
        (("other", exact, word), "IntegerDecode.check"),
        ((name, mask, word | (1 << 32)), "IntegerDecode.valid"),
        ((name, 0, 1), "IntegerDecode.valid"),
    ):
        path.write_text("import Std\n" + native.decoding.proof(ROOT, [*rows, extra]))
        result = subprocess.run(args, capture_output=True, text=True)
        diagnostics = result.stdout + result.stderr
        if not result.returncode or expected not in diagnostics or "is false" not in diagnostics:
            raise AssertionError(f"Lean did not reject {extra} as expected: {diagnostics}")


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

    check_decode_proof(out, bus["integerOpcodes"])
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
