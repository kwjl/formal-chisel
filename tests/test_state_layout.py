"""Full two-state translation tests for split and ordered memory updates."""

import unittest

import test_hw_equiv


SPLIT = """module Top(input clk, input [1:0] a, r, input [7:0] d,
                     input [1:0] m, output [7:0] y);
  logic [7:0] cells [3:0];
  always @(posedge clk) if (m[0]) cells[a][3:0] <= d[3:0];
  always @(posedge clk) if (m[1]) cells[a][7:4] <= d[7:4];
  assign y = cells[r];
endmodule"""
ORDERED = """module Top(input clk, input [2:0] a, b, r, d, e,
                       input [1:0] m, output [2:0] y);
  logic [2:0] cells [0:4];
  always @(posedge clk) begin
    if (m[0]) cells[a] <= d;
    if (m[1]) cells[b] <= e;
  end
  assign y = cells[r];
endmodule"""
FORWARD = """module Leaf(input clk, x, output y); assign y = x; endmodule
module Pass(input clk, x, output y); Leaf l(clk, x, y); endmodule
module Top(input clk, x, output reg y);
  wire t;
  Pass u(clk, x, t);
  always @(posedge clk) y <= t;
endmodule"""


class StateLayoutTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp
    prove = test_hw_equiv.HWEquivalenceTest.prove
    expect_counterexample = test_hw_equiv.HWEquivalenceTest.expect_counterexample

    def test_disjoint_slices(self):
        single = SPLIT.replace("clk) if (m[0])", "clk) begin if (m[0])")
        single = single.replace("always @(posedge clk) if (m[1])", "if (m[1])")
        single = single.replace("assign y", "end assign y")
        proof = self.prove(SPLIT, single)
        self.assertIn('["cells", 32]', proof)
        self.assertNotIn("watchIndex", proof)
        self.expect_counterexample(SPLIT.replace("d[7:4]", "d[3:0]"), single)
        self.expect_counterexample(SPLIT.replace("m[1]", "m[0]"), single)
        for change in ("cells[a][3:0]", "cells[r][7:4]"):
            with self.assertRaisesRegex(ValueError, "cannot translate"):
                self.prove(SPLIT.replace("cells[a][7:4]", change), single)

    def test_non_power_of_two_multiwrite(self):
        explicit = ORDERED.replace("if (m[0])", "if (m[0] && a < 5)").replace(
            "if (m[1])", "if (m[1] && b < 5)").replace("y = cells[r]", "y = r < 5 ? cells[r] : 0")
        self.assertIn('["cells", 15]', self.prove(ORDERED, explicit))
        # A simultaneous write to the same address must keep the second data.
        first, second = ORDERED.splitlines()[4:6]
        changed = ORDERED.replace(first, "$swap").replace(second, first).replace("$swap", second)
        self.expect_counterexample(changed, ORDERED)

    def test_unused_clock_chain(self):
        self.prove(FORWARD, FORWARD)
        with self.assertRaisesRegex(ValueError, "data use of clock"):
            self.prove(FORWARD.replace("assign y = x", "assign y = x ^ clk"), FORWARD)


if __name__ == "__main__":
    unittest.main()
