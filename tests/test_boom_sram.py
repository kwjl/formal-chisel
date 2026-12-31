"""Exercise the byte-checked memory lowering with deliberately corrupted RTL."""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from test_hw_equiv import build
import boom_sram
import boom_sram_proof
from boom_reset import transform

RAM = """module Mask(
  input W0_clk,
  input [2:0] W0_addr, R0_addr,
  input [1:0] W0_mask,
  input [7:0] W0_data,
  output [7:0] R0_data
);
  var logic [7:0] Memory[0:6];
  always @(posedge W0_clk) begin
    if (W0_mask[0])
      Memory[W0_addr][32'h0 +: 4] <= W0_data[3:0];
    if (W0_mask[1])
      Memory[W0_addr][32'h4 +: 4] <= W0_data[7:4];
  end // always @(posedge)
  assign R0_data = 1'b1 ? Memory[R0_addr] : 8'bx;
endmodule

"""


class SRAMTest(unittest.TestCase):
    def setUp(self):
        self.bulk = {"Mask.sv": transform(RAM, "Mask", {"Mask"}).encode()}
        self.rtl = boom_sram.lower_split(self.bulk)
        self.assertNotIn(b"Memory <=", self.rtl["Mask.sv"])
        self.assertIn(b"Memory[W0_addr][32'h4 +: 4] <= W0_data[7:4]", self.rtl["Mask.sv"])

    @unittest.skipUnless(shutil.which("iverilog") and shutil.which("vvp"), "needs Icarus")
    def test_partial_write_after_reset(self):
        # Check physical retention independently of what the masked read sees.
        bench = """
module test;
  reg fcClear, W0_clk = 0;
  reg [2:0] W0_addr = 0, R0_addr = 0;
  reg [1:0] W0_mask;
  reg [7:0] W0_data;
  wire [7:0] R0_data;
  Mask dut(.*);
  task tick(input clear, input [1:0] mask, input [7:0] data, visible, raw);
    begin
      fcClear = clear; W0_mask = mask; W0_data = data;
      #1 W0_clk = 1; #1 W0_clk = 0;
      if (R0_data !== visible || dut.Memory[0] !== raw)
        $fatal(1, "read %h backing %h, expected %h %h", R0_data, dut.Memory[0], visible, raw);
    end
  endtask
  initial begin
    dut.Memory[0] = 'hcf;
    tick(1, 0, 'h00, 'h00, 'hcf);
    tick(0, 1, 'hf5, 'h05, 'hc5);
    tick(0, 2, 'hab, 'ha5, 'ha5);
    tick(1, 3, 'hff, 'h00, 'hff);
    tick(0, 2, 'h60, 'h60, 'h6f);
  end
endmodule
"""
        with tempfile.TemporaryDirectory() as d:
            Path(d, "Mask.sv").write_bytes(self.rtl["Mask.sv"] + bench.encode())
            subprocess.run(["iverilog", "-g2012", "-s", "test", "-o", "sim", "Mask.sv"],
                           cwd=d, check=True)
            subprocess.run(["vvp", "sim"], cwd=d, check=True)

    def test_reject_unsafe_rewrites(self):
        source = self.bulk["Mask.sv"].decode()
        for change in (source.replace("32'h4", "32'h3"),
                       source.replace("32'h4", "32'h0"),
                       source.replace("Memory[R0_addr]", "Memory[R0_addr+1]")):
            with self.assertRaises(ValueError):
                boom_sram.parse(change)
        with self.assertRaisesRegex(ValueError, "outside SRAM"):
            boom_sram_proof.table("bad", dict(self.rtl, core=b"b"), dict(self.bulk, core=b"a"))

    def test_binds_the_actual_mask_and_write(self):
        # Bypass the production digest gate to exercise the Lean checker
        # on valid SystemVerilog implementing a different transition.
        code = (boom_sram_proof.ROOT / "formal/BoomSRAM.lean").read_text()
        code += "\nnamespace BoomSRAM\n" + boom_sram_proof.table("clean", self.rtl, self.bulk)
        self.assertNotIn("native_decide", code)
        # Length is part of the encoding. The data natural alone cannot
        # distinguish an appended NUL, including inside UTF-8 fragments.
        literal = boom_sram_proof._bytes("αMemory".encode() + b"\0")
        code += f"""
example : Bytes.str "αMemory" ++ Bytes.pack [0] = {literal} := by decide +kernel
example : Bytes.str "αMemory" ≠ {literal} := by decide +kernel
example : (Bytes.str "αMemory").mentionsMemory = true := by decide +kernel
example : (Bytes.str "Memory0").mentionsMemory = true := by decide +kernel
example : (Bytes.str "Memo").mentionsMemory = false := by decide +kernel
"""
        for j, (src, dst) in enumerate([
                (b"fcValid_0[R0_addr]", b"fcValid_1[R0_addr]"),
                (b"fcValid_0[W0_addr] <= 1'b1", b"fcValid_0[W0_addr] <= 1'b0"),
                (b"if (W0_mask[1])", b"if (W0_mask[0])"),
                (b"fcValid_1 <= '0", b"fcValid_1 <= '1")]):
            changed = self.rtl["Mask.sv"].replace(src, dst)
            self.assertNotEqual(changed, self.rtl["Mask.sv"])
            name = f"mutant{j}"
            pair = boom_sram_proof.table(name, {"Mask.sv": changed}, self.bulk)
            code += pair.split("theorem")[0]
            code += f"example : {name}.all Pair.check = false := by decide +kernel\n"
        code += "end BoomSRAM\n"
        with tempfile.TemporaryDirectory() as d, patch.dict(os.environ, FC_LEAN_MODULES="1"):
            build.lean(Path(d), "CheckSRAM.lean", code, module=True)
            audit = Path(d) / "Audit.lean"
            audit.write_text("import CheckSRAM\n#print axioms BoomSRAM.cleanBytes\n")
            report = subprocess.check_output(
                [boom_sram_proof.ROOT / ".tools/sail/lean/bin/lean", audit],
                env=dict(os.environ, LEAN_PATH=d), text=True)
            self.assertIn("'BoomSRAM.cleanBytes' does not depend on any axioms", report)


if __name__ == "__main__":
    unittest.main()
