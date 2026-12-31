"""An observed DUT must still be proved for all of its input values."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
from comb_proof import extract


SOURCE = """module Unit(input a, b, output y);
  wire gate = a & b;
  assign y = ~gate;
endmodule
module Probe(input a, output tap);
  Unit dut(.a(a), .b(1'b0));
  assign tap = dut.gate;
endmodule
"""


def translate(source, *, pins=None, wrapper="Probe", instance="dut", closure=True):
    return extract(source, "Unit", {"a": 1, "b": 1} if pins is None else pins, {"y": 1},
                   "bare", slice=True, module_closure=closure,
                   root_instances={"Unit": (wrapper, instance)},
                   views=[("observed", {"dut.a": 1, "dut.b": 1}, {"tap": 1}, "Probe")])


class InstanceTest(unittest.TestCase):
    def test_same_as_separate_roots(self):
        bare = extract(SOURCE, "Unit", {"a": 1, "b": 1}, {"y": 1}, "bare", slice=True)
        probe = extract(SOURCE, "Probe", {"dut.a": 1, "dut.b": 1}, {"tap": 1},
                        "observed", slice=True)
        for closure in (True, False):
            self.assertEqual(translate(SOURCE, closure=closure), bare + probe)
        with patch("comb_proof._translate", return_value=None):
            self.assertEqual(translate(SOURCE), bare + probe)

    def test_hidden_pin(self):
        # Following the wrapper's zero driver would incorrectly allow the
        # 'b' operand to disappear from the bare DUT's contract.
        with self.assertRaisesRegex(ValueError, "undeclared slice input b"):
            translate(SOURCE, pins={"a": 1})

    def test_missing_instance(self):
        with self.assertRaisesRegex(ValueError, "expected Probe.missing to instantiate Unit"):
            translate(SOURCE, instance="missing")

    def test_derived_clock(self):
        source = """module Data(input clk, d, output reg y);
  always @(posedge clk) y <= d;
endmodule
module Child(input clk, d, output y);
  Data dut(.clk(~clk), .d(d), .y(y));
endmodule"""
        with self.assertRaisesRegex(ValueError, "derived clock on slice anchor"):
            extract(source, "Data", {"d": 1}, {"y.next": 1}, "clocked", slice=True,
                    root_instances={"Data": ("Child", "dut")})

    def test_missing_root(self):
        with self.assertRaisesRegex(ValueError, "plain SystemVerilog slice root"):
            extract(SOURCE, "Probe", {"dut.a": 1}, {"tap": 1}, "root", slice=True,
                    root_instances={"Unit": ("Probe", "dut")})


if __name__ == "__main__":
    unittest.main()
