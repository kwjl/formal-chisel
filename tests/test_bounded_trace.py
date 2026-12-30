"""Ensure a discrepancy two clock edges away is visible to the prefix miter."""

import subprocess
import unittest
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
import bounded_trace


TWO_EDGES = """module Top(input clk, input [3:0] x, input gate,
                         output [3:0] auto_buffer_out_a_bits_data, output auto_buffer_out_d_ready);
  reg [3:0] front, rear;
  reg ready;
  always @(posedge clk) begin
    front <= gate ? x : front;
    rear <= front;
    ready <= x[1];
  end
  assign auto_buffer_out_a_bits_data = rear;
  assign auto_buffer_out_d_ready = ready;
endmodule"""


class BoundedTraceTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def prove(self, native, reference=TWO_EDGES):
        (self.native / "Top.sv").write_text(native)
        (self.reference / "Top.sv").write_text(reference)
        a, hw, h = hw_equiv._translate(self.native, "Top", "hw", layout=True)
        b, ref, r = hw_equiv._translate(self.reference, "Top", "firrtl", layout=True)
        return bounded_trace.prove_tilelink(a, hw, b, ref, {"hw": h, "firrtl": r}, self.root, build.lean)

    def test_complete_prefix(self):
        proof = self.prove(TWO_EDGES.replace("gate ? x : front", "!gate ? front : x")).read_text()
        self.assertIn("theorem trace", proof)
        self.assertIn("Layer0.packedHW (Layer1.packedHW (Layer2.initialHW q (u 0)) (u 1)) (u 2)", proof)

    def test_late_mutation(self):
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                self.prove(TWO_EDGES.replace("gate ? x", "gate ? ~x"))
        self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_third_edge(self):
        reference = """module Top(input clk, x, output auto_buffer_out_b_ready);
          reg r1, r2, r3;
          always @(posedge clk) begin
            r1 <= x;
            r2 <= r1;
            r3 <= r2;
          end
          assign auto_buffer_out_b_ready = r3;
        endmodule"""
        self.prove(reference, reference)
        proof = (self.root / "BoomTileLinkBCE.lean").read_text()
        self.assertIn("Layer3.initialHW q (u 0)", proof)
        self.assertIn("Layer3.initialRef q (u 0)", proof)
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                self.prove(reference.replace("r1 <= x", "r1 <= ~x"), reference)
        self.assertEqual(err.exception.cmd[-1].name, "BoomTileLinkBCE.lean")
        self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_empty_interface(self):
        renamed = TWO_EDGES.replace("auto_buffer_", "other_")
        with self.assertRaisesRegex(ValueError, "missing TileLink"):
            self.prove(renamed, renamed)


if __name__ == "__main__":
    unittest.main()
