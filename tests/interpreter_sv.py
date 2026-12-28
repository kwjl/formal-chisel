"""Cycle-by-cycle comparison of two independently compiled Rocket designs.

Only the public ports of each module are probed. The tile also executes a short
RV64 program against a TileLink responder and checks the two store values,
independently of the reference implementation.
"""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

MODULES = ("RocketTile", "Rocket", "Frontend", "BTB", "IBuf", "ShiftQueue")


def ports(directory, name):
    """Read only the flattened external interface emitted by the Icarus profile."""
    text = (directory / (name + ".sv")).read_text()
    header = text.split("module " + name + "(", 1)[1].split(");", 1)[0]
    result = {}
    for field in header.split(","):
        match = re.fullmatch(r"\s*(input|output)\s+(?:\[(\d+):0\]\s*)?(\w+)\s*", field)
        if not match:
            raise ValueError(f"Unsupported {name} port {field!r}")
        direction, msb, key = match.groups()
        result[key] = (direction, 1 + int(msb or 0))
    if not {"clock", "reset"} <= result.keys():
        raise ValueError(f"Missing clock or reset on {name}")
    return result


# Boot from a cacheable line. Exercise a multiply, two control hazards, an
# uncached store and reload, and a store that depends on the reloaded value.
# Each failed BNE lands at the error path and writes -1 to address 0x1004.
PROGRAM = (
    0x00700093,  # addi x1, x0, 7
    0x00600113,  # addi x2, x0, 6
    0x022081B3,  # mul  x3, x1, x2
    0x02A00213,  # addi x4, x0, 42
    0x02419063,  # bne  x3, x4, +32
    0x000012B7,  # lui  x5, 1
    0x0032A023,  # sw   x3, 0(x5)
    0x0002A303,  # lw   x6, 0(x5)
    0x00331863,  # bne  x6, x3, +16
    0x00130393,  # addi x7, x6, 1
    0x0072A223,  # sw   x7, 4(x5)
    0x0000006F,  # jal  x0, 0
    0xFFF00393,  # addi x7, x0, -1
    0x0072A223,  # sw   x7, 4(x5)
    0x0000006F,  # jal  x0, 0
    0x00000013,  # nop
)


def tile_test():
    image = "".join(f"{word:08x}" for word in reversed(PROGRAM))
    return f"""
  localparam [511:0] program_line = 512'h{image};
  reg [511:0] pending;
  reg [31:0] memory_word;
  integer beats, stores, loads, retired;
  always @(posedge clock) begin
    if (reset) begin
      beats <= 0; stores <= 0; loads <= 0; retired <= 0;
      memory_word <= 0;
      auto_buffer_out_d_valid <= 0;
      auto_buffer_out_a_ready <= 1;
    end else begin
      if (auto_trace_source_out_insns_0_valid) begin
        if (auto_trace_source_out_insns_0_exception)
          $fatal(1, "exception at %h", auto_trace_source_out_insns_0_iaddr);
        if (retired < 12 &&
            (auto_trace_source_out_insns_0_iaddr !== 40'h0080000000 + 4*retired ||
             auto_trace_source_out_insns_0_insn !== program_line[32*retired+:32]))
          $fatal(1, "unexpected instruction %h at %h",
                 auto_trace_source_out_insns_0_insn, auto_trace_source_out_insns_0_iaddr);
        retired <= retired + 1;
      end
      if (auto_buffer_out_d_valid && auto_buffer_out_d_ready) begin
        if (beats == 1) begin
          auto_buffer_out_d_valid <= 0;
          auto_buffer_out_a_ready <= 1;
        end else begin
          beats <= beats - 1;
          auto_buffer_out_d_bits_data <= pending[127:0];
          pending <= pending >> 128;
        end
      end
      if (auto_buffer_out_a_valid && auto_buffer_out_a_ready) begin
        auto_buffer_out_a_ready <= 0;
        auto_buffer_out_d_valid <= 1;
        auto_buffer_out_d_bits_source <= auto_buffer_out_a_bits_source;
        auto_buffer_out_d_bits_size <= auto_buffer_out_a_bits_size;
        auto_buffer_out_d_bits_opcode <= 1;
        case (auto_buffer_out_a_bits_opcode)
          4: begin // Get, acknowledge a line or the uncached word.
            if (auto_buffer_out_a_bits_size == 6) begin
              beats <= 4;
              if (auto_buffer_out_a_bits_address == 32'h80000000) begin
                auto_buffer_out_d_bits_data <= program_line[127:0];
                pending <= program_line >> 128;
              end else begin
                auto_buffer_out_d_bits_data <= {{4{{32'h00000013}}}};
                pending <= {{16{{32'h00000013}}}};
              end
            end else begin
              if (auto_buffer_out_a_bits_address !== 32'h1000 ||
                  auto_buffer_out_a_bits_size !== 2 || stores != 1)
                $fatal(1, "unexpected load %h", auto_buffer_out_a_bits_address);
              beats <= 1; loads <= loads + 1;
              auto_buffer_out_d_bits_data <= memory_word;
            end
          end
          0, 1: begin // PutFullData or PutPartialData, return AccessAck.
            beats <= 1;
            auto_buffer_out_d_bits_opcode <= 0;
            auto_buffer_out_d_bits_data <= 0;
            if (auto_buffer_out_a_bits_size !== 2) $fatal(1, "wrong store width");
            if (stores == 0 && auto_buffer_out_a_bits_address === 32'h1000 &&
                auto_buffer_out_a_bits_mask === 16'h000f &&
                auto_buffer_out_a_bits_data[31:0] === 42)
              memory_word <= auto_buffer_out_a_bits_data[31:0];
            else if (!(stores == 1 && loads == 1 &&
                       auto_buffer_out_a_bits_address === 32'h1004 &&
                       auto_buffer_out_a_bits_mask === 16'h00f0 &&
                       auto_buffer_out_a_bits_data[63:32] === 43))
              $fatal(1, "unexpected store %h mask %h data %h",
                     auto_buffer_out_a_bits_address, auto_buffer_out_a_bits_mask,
                     auto_buffer_out_a_bits_data);
            stores <= stores + 1;
          end
          default: $fatal(1, "unsupported TileLink request");
        endcase
      end
    end
  end
  initial begin
    auto_reset_vector_in = 32'h80000000;
    auto_buffer_out_e_ready = 1;
    auto_buffer_out_c_ready = 1;
    #2;
    for (cycle=0; cycle<500; cycle=cycle+1) begin
      reset = cycle < 10;
      step();
    end
    if (stores !== 2 || loads !== 1 || retired < 12)
      $fatal(1, "boot incomplete (%d stores, %d loads, %d retired)", stores, loads, retired);
    $display("retired %d instructions, stored 42 and 43", retired);
    $finish;
  end
"""


def module_test(module, inputs, cycles):
    random = []
    for name in inputs:
        if name in {"clock", "reset"}:
            continue
        random.append(f"      {name} = {{$random(seed), $random(seed)}};")
        if module == "Rocket" and any(x in name for x in ("xcpt", "interrupt", "replay", "nack")):
            random.append(f"      if (cycle < {cycles * 3 // 5} || cycle % 8 != 0) {name} = 0;")
    directed = {
        "Rocket": f"""
      io_imem_resp_bits_pc[1:0] = 0;
      io_hartid = 0;
      if (cycle < {cycles // 2}) begin
        io_imem_resp_valid = 1;
        io_imem_resp_bits_btb_taken = 0;
        case (cycle % 9)
          0: io_imem_resp_bits_data = 32'h00900093;
          1: io_imem_resp_bits_data = 32'h00700113;
          2: io_imem_resp_bits_data = 32'h002081b3;
          3: io_imem_resp_bits_data = 32'h023081b3;
          4: io_imem_resp_bits_data = 32'h00118063;
          5: io_imem_resp_bits_data = 32'h0020b023;
          6: io_imem_resp_bits_data = 32'h0000b103;
          7: io_imem_resp_bits_data = 32'h00010001;
          8: io_imem_resp_bits_data = 32'h0030006f;
        endcase
      end
""",
        "Frontend": """
      io_cpu_might_request = 1;
      io_cpu_req_valid = (cycle % 47 == 3);
      io_cpu_req_bits_pc = 32'h80000000 + ((cycle % 128) << 1);
""",
        "BTB": """
      io_flush = (cycle % 3071 == 2097);
      io_req_bits_addr = 39'h80000000 + (io_req_bits_addr % 48) * 2;
      io_btb_update_bits_pc = 39'h80000000 + (io_btb_update_bits_pc % 48) * 2;
      io_btb_update_bits_br_pc = io_btb_update_bits_pc | (io_btb_update_bits_br_pc[1] << 1);
      io_btb_update_bits_prediction_entry = 28;
""",
        "IBuf": """
      io_imem_bits_pc[0] = 0;
      if (io_imem_bits_pc[1]) io_imem_bits_btb_bridx = 1;
""",
        "ShiftQueue": "",
    }
    active = {
        "Rocket": "io_imem_progress",
        "Frontend": "io_cpu_resp_valid",
        "BTB": "io_resp_valid",
        "IBuf": "io_inst_0_valid",
        "ShiftQueue": "io_deq_valid",
    }
    return f"""
  integer seed, active;
  initial begin
    seed = 22357;
    active = 0;
    #2;
    for (cycle=0; cycle<{cycles}; cycle=cycle+1) begin
      reset = cycle < 3;
      {chr(10).join(random)}
      {directed[module]}
      step();
      if ({active[module]} === 1) active = active + 1;
    end
    if (active == 0) $fatal(1, "no activity");
    $display("%d active cycles", active);
    $finish;
  end
"""


def bench(module, interface, cycles):
    signals, inputs, outputs = [], [], []
    for name, (direction, width) in interface.items():
        if direction == "input":
            signals.append(f"  reg [{width - 1}:0] {name} = 0;")
            inputs.append(name)
        else:
            signals.append(f"  wire [{width - 1}:0] {name};")
            outputs.append(name)
    stimulus = tile_test() if module == "RocketTile" else module_test(module, inputs, cycles)
    return f"""
module tb;
{chr(10).join(signals)}
  {module} dut(.*);
  integer cycle;
  task step;
    begin
      #2; $display("sample %b", {{{", ".join(outputs)}}});
      #2; clock = 1;
      #2; clock = 0;
    end
  endtask
{stimulus}
endmodule
"""


def simulate(directory, test, work, variant):
    output = work / (test.stem + "_" + variant)
    subprocess.run(
        [
            "iverilog",
            "-g2012",
            "-DRANDOMIZE_REG_INIT",
            "-DRANDOM=32'h0",
            "-DVERILATOR",
            "-DPRINTF_COND=0",
            "-DASSERT_VERBOSE_COND=0",
            "-DSTOP_COND=0",
            "-s",
            "tb",
            "-Y.sv",
            "-y",
            directory,
            "-o",
            output,
            test,
            directory / "plusarg_reader.v",
        ],
        check=True,
    )
    trace = subprocess.run(["vvp", output], check=False, text=True, stdout=subprocess.PIPE, timeout=180)
    if trace.returncode:
        raise RuntimeError(f"{variant} {test.stem} simulation failed\n{trace.stdout[-1300:]}")
    lines = trace.stdout.splitlines()
    report = next((s for s in lines if "active cycles" in s or "retired " in s), "")
    if not report:
        raise RuntimeError(f"{variant} {test.stem} did not finish")
    return [s[7:] for s in lines if s.startswith("sample ")], " ".join(report.split())


def prove_buffers(oracle, native, work):
    """Check the two buffer transition functions at their actual RocketTile parameters."""
    from native import prove

    for name, registers in (("ShiftQueue", 50), ("IBuf", 9)):
        interface = ports(oracle, name)
        if interface != ports(native, name):
            raise ValueError(f"Different {name} interfaces")
        # Use an identical port order in both wrappers, without tying off reset
        # or constraining the data, control or handshake inputs.
        formals = []
        for key, (direction, width) in interface.items():
            size = f"[{width - 1}:0] " if width > 1 else ""
            formals.append(f"{direction} {size}{key}")
        wrappers = []
        if name == "IBuf":
            rvc = (oracle / "RVCExpander.sv").read_text()
            if rvc != (native / "RVCExpander.sv").read_text():
                raise ValueError("Different RVCExpander RTL")
            wrappers.append(rvc)
        for directory, prefix in ((oracle, "Oracle"), (native, "Native")):
            wrapper = prefix + name
            rtl = (directory / (name + ".sv")).read_text()
            if name == "IBuf" and prefix == "Native":
                # The first register is named by the enclosing Scala binding
                # in the reference. Rename only this one state variable.
                if not re.search(r"^  reg\s+_reg;", rtl, re.MULTILINE) or re.search(r"\bnBufValid\b", rtl):
                    raise ValueError("Unexpected IBuf state mapping")
                rtl = re.sub(r"\b_reg\b", "nBufValid", rtl)
            wrappers.append(rtl.replace(f"module {name}(", f"module {wrapper}DUT(", 1))
            wrappers.append(f"module {wrapper}({', '.join(formals)});\n  {wrapper}DUT dut(.*);\nendmodule\n")
        pair = work / (name + "-pair.sv")
        pair.write_text("\n".join(wrappers))
        prove(pair, name, registers)


def compare(oracle, native, work, modules=MODULES, cycles=2000):
    """Compare every output on every cycle, retaining all four logic states."""
    work.mkdir(parents=True, exist_ok=True)
    for name in modules:
        interface = ports(oracle, name)
        if interface != ports(native, name):
            raise ValueError(f"{name} flattened SV interfaces differ")
        test = work / (name + ".sv")
        test.write_text(bench(name, interface, cycles))
        expected, message = simulate(oracle, test, work, "oracle")
        actual, _ = simulate(native, test, work, "native")
        count = 500 if name == "RocketTile" else cycles
        if len(expected) != count or len(actual) != count:
            raise ValueError(f"{name} incomplete simulation")
        for cycle, (a, b) in enumerate(zip(expected, actual)):
            if a == b:
                continue
            offset = 0
            for port, (direction, width) in interface.items():
                if direction != "output":
                    continue
                left, right = a[offset : offset + width], b[offset : offset + width]
                if left != right:
                    raise AssertionError(f"{name}.{port} cycle {cycle}: Scala {left}, native {right}")
                offset += width
            raise AssertionError(f"Bad trace record at cycle {cycle}")
        print(f"{name} agrees over {count} cycles ({message})", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("native", type=Path)
    parser.add_argument("--modules", nargs="+", default=MODULES, choices=MODULES)
    parser.add_argument("--cycles", type=int, default=2000)
    parser.add_argument("--prove", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        compare(args.oracle, args.native, Path(tmp), args.modules, args.cycles)
        if args.prove:
            prove_buffers(args.oracle, args.native, Path(tmp))
