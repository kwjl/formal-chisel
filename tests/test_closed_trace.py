"""Closed projections, including cross-design dependencies and hostile edits."""

import json
import subprocess
import unittest
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
import closed_trace


# The open output reaches a native-only register through two clock edges.
# Only the reference has the dependency second <- first, so closing either
# model in isolation would miss an edge of this path.
REFERENCE = """module Top(input clk, gate, input [3:0] x, output [3:0] closed, open);
  reg [3:0] front, rear, first, second;
  always @(posedge clk) begin
    front <= gate ? rear ^ x : front;
    rear <= front;
    first <= x;
    second <= first;
  end
  assign closed = front + rear;
  assign open = second;
endmodule"""
NATIVE = REFERENCE.replace("first, second;", "first, second, extra;").replace(
    "first <= x;", "extra <= x; first <= ~extra;").replace(
    "second <= first;", "second <= x;").replace("rear ^ x", "x ^ rear")


class ClosedTraceTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def models(self, native=NATIVE, reference=REFERENCE):
        (self.native / "Top.sv").write_text(native)
        (self.reference / "Top.sv").write_text(reference)
        a, hw, h = hw_equiv._translate(self.native, "Top", "hw", layout=True)
        b, ref, r = hw_equiv._translate(self.reference, "Top", "firrtl", layout=True)
        return a, hw, b, ref, {"hw": h, "firrtl": r}

    def prove(self, *designs):
        return closed_trace.prove_closed(*self.models(*designs), self.root, build.lean)

    def test_cyclic_and_open_cones(self):
        proof = self.prove()
        self.assertIn("induction xs", proof.read_text())
        report = json.loads(proof.with_suffix(".json").read_text())
        self.assertEqual(report["closed_outputs"], ["closed"])
        self.assertEqual(report["remaining_outputs"], ["open"])
        self.assertEqual(report["closed_state"], ["front", "rear"])

    def test_constant_only(self):
        reference = """module Top(input clk, x, output a, b);
          reg q;
          always @(posedge clk) q <= x;
          assign a = 1'b0;
          assign b = q;
        endmodule"""
        native = reference.replace("reg q;", "reg q, extra;").replace(
            "q <= x;", "begin q <= extra; extra <= x; end")
        report = json.loads(self.prove(native, reference).with_suffix(".json").read_text())
        self.assertEqual(report["closed_outputs"], ["a"])
        self.assertEqual(report["closed_state"], [])

    def test_state_only(self):
        native, reference = (d.replace("front + rear", "first") for d in (NATIVE, REFERENCE))
        report = json.loads(self.prove(native, reference).with_suffix(".json").read_text())
        self.assertEqual(report["closed_outputs"], [])
        self.assertEqual(report["closed_state"], ["front", "rear"])

    def test_unbound_wire(self):
        a, hw, b, ref, digests = self.models()
        with self.assertRaisesRegex(ValueError, "unbound"):
            bad = hw.replace(" :=\n", " :=\n  let v123456 := q999999\n", 1)
            closed_trace.prove_closed(a, bad, b, ref, digests, self.root, build.lean)

    def test_mutations(self):
        run = subprocess.run
        for before, after in (("front + rear", "front ^ rear"), ("rear <= front", "rear <= ~front")):
            with self.subTest(before=before), patch(
                    "subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
                with self.assertRaises(subprocess.CalledProcessError) as err:
                    self.prove(NATIVE.replace(before, after))
                self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)
                self.assertFalse((self.root / "BoomClosedTrace.json").exists())


if __name__ == "__main__":
    unittest.main()
