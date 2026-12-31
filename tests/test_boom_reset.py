"""Reset transformation guards and a real import through the closed Lean theorem."""

import json
import os
import subprocess
import unittest
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
import boom_equiv
import boom_reset

PIPE = """module Pipe(input clk, reset, input [5:0] d, output [5:0] y);
  reg [5:0] a, c, later, far;
  reg [2:0] hi, lo;
  always @(posedge clk) begin
    a <= reset ? 0 : {hi, lo};
    hi <= reset ? 0 : c[5:3];
    lo <= reset ? 0 : c[2:0];
    c <= reset ? 0 : (later ^ a);
    later <= reset ? 0 : far;
    far <= reset ? 0 : d;
  end
  assign y = a;
endmodule
module Top(input clk, reset, input [5:0] d, output [5:0] y);
  reg fcStart;
  always @(posedge clk) fcStart <= reset;
  wire [5:0] data;
  Pipe core(clk, reset, d, data);
  assign y = (reset | fcStart) ? 0 : data;
endmodule
"""


class ResetTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def prove(self, rtl):
        # A matching bug on both sides passes ordinary equivalence.
        (self.native / "Top.sv").write_text(rtl)
        (self.reference / "Top.sv").write_text(rtl.replace("later ^ a", "a ^ later"))
        a, x, h = hw_equiv._translate(self.native, "Top", "hw", layout=True)
        b, y, r = hw_equiv._translate(self.reference, "Top", "firrtl", layout=True)
        with patch.dict(os.environ, FC_LEAN_MODULES="1"):
            boom_equiv.prove_outputs(a, x, b, y, {"hw": h, "firrtl": r}, self.root,
                                     build.lean, deterministic=True)

    def test_independent_reset(self):
        self.prove(PIPE)
        result = json.loads((self.root / "BoomFullTrace.json").read_text())
        self.assertEqual(result["closed_fields"], 7)
        self.assertEqual(result["reset"], "independentPowerUp")
        self.assertEqual(result["open_reads"], [])

    def test_late_hold_rejected(self):
        with self.assertRaises(subprocess.CalledProcessError):
            self.prove(PIPE.replace("far <= reset ? 0", "far <= reset ? far"))

    def test_clear_and_software_write(self):
        src = """module CSR(
  input clk,
  input [63:0] data
);
  reg [63:0] reg_mscratch;
  always_ff @(posedge clk)
    reg_mscratch <= data;
endmodule
"""
        guarded = boom_reset.transform(src, "CSR", {"CSR"})
        self.assertIn("reg_mscratch <= fcClear ? '0 : (data);", guarded)
        with self.assertRaisesRegex(ValueError, "previously transformed"):
            boom_reset.transform(guarded, "CSR", {"CSR"})
        with self.assertRaisesRegex(ValueError, "multiple sequential drivers"):
            boom_reset.transform(src.replace("endmodule", src[src.index("  always"):]), "CSR", {"CSR"})

    def test_reject_modified_export_before_writes(self):
        f = self.native / "BoomTile.sv"
        f.write_text(PIPE)
        for names in ("BoomTile.sv", "../BoomTile.sv", "BoomTile.sv\n./BoomTile.sv"):
            (self.native / "filelist.f").write_text(names)
            with self.assertRaises(ValueError):
                boom_reset.apply_reset(self.native)
            self.assertEqual(f.read_text(), PIPE)


if __name__ == "__main__":
    unittest.main()
