"""Fail closed on skipped initial values, altered registers and wrong time steps."""

import subprocess
import unittest
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
import boom_equiv
import boom_trace
from state_layout import plan


# Two clocked assignments separate the native-only latch from the output.
# A nonzero input could hide the disagreement after the first edge.
NATIVE = """module Top(input clk, input i, output y);
  reg first, last, only;
  always @(posedge clk) begin
    only <= i;
    first <= only;
    last <= first;
  end
  assign y = last;
endmodule"""
REF = NATIVE.replace("last, only", "last").replace("only <= i;", "").replace("first <= only;", "first <= i;")


class TraceTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def test_replay(self):
        def model(folder, source, name):
            (folder / "Top.sv").write_text(source)
            sig, body, _ = hw_equiv._translate(folder, "Top", name, layout=True)
            return boom_equiv.Transition(sig, body, name)

        a = model(self.native, NATIVE, "hw")
        b = model(self.reference, REF, "firrtl")
        mapping = plan(a.signature, b.signature)

        def run(initial, depth=2, flag="only"):
            return boom_trace.replay(a, b, mapping, initial, flag, "y", depth)

        body = run({"last": 1})
        proof = """import Init
noncomputable section
""" + body + """
theorem replay : native 1 = 5 ∧ native 0 = 4 ∧ reference = 4 := by decide +kernel
end
"""
        build.lean(self.root, "ReplayTest.lean", proof, module=True, export=False)
        for init in ({"missing": 1}, {"last": 2}, {"only": 1}, {"first": -1}):
            with self.assertRaisesRegex(ValueError, "initial assignment"):
                run(init)
        with self.assertRaisesRegex(ValueError, "native-only"):
            run({}, flag="last")
        with self.assertRaisesRegex(ValueError, "output cone"):
            run({}, depth=1)

    def test_reset_reads_old_flag(self):
        native = """module Top(input clk, reset, input [3:0] x, output [3:0] y);
          reg [3:0] d;
          assign y = d;
          reg flag;
          always @(posedge clk) begin
            flag <= reset | flag;
            if (reset) d <= flag ? 4'd3 : 4'd2; else d <= x;
          end
        endmodule"""
        ref = """module Top(input clk, reset, input [3:0] x, output [3:0] y);
          reg [3:0] d;
          assign y = d;
          always @(posedge clk) d <= reset ? 4'd3 : x;
        endmodule"""

        def read(folder, rtl, name):
            (folder / "Top.sv").write_text(rtl)
            sig, body, _ = hw_equiv._translate(folder, "Top", name, layout=True)
            return boom_equiv.Transition(sig, body, name)

        a = read(self.native, native, "hw")
        b = read(self.reference, ref, "firrtl")
        mapping = plan(a.signature, b.signature)
        body = boom_trace.replay(a, b, mapping, {}, "flag", "d", 0, reset_update=True)
        code = f"""import Init
noncomputable section
{body}
theorem first : native 0 = 2 ∧ native 1 = reference ∧ reference = 3 := by decide +kernel
end
"""
        build.lean(self.root, "First.lean", code, module=True, export=False)

        def check(bit):
            proof, _ = boom_equiv.miter(a, b, mapping, ["d"], state=True,
                                        required_state=(["flag"], bit))
            build.lean(self.root, "Next.lean", "import Std.Tactic.BVDecide\n" + proof,
                       module=True, export=False)

        check(1)
        # Conflicting duplicate fields could make the premise vacuously false.
        with self.assertRaisesRegex(ValueError, "state premise"):
            boom_equiv.miter(a, b, mapping, ["d"], state=True, required_state=(["flag", "flag"], 1))
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                check(0)
            self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_initialization(self):
        fields = [[f"lsu.dis_uops_{i}_bits_{field}", bits] for i in range(3)
                  for field, bits in (("debug_tsrc", 3), ("iw_p1_speculative_child", 3),
                                      ("iw_p2_speculative_child", 3), ("rxq_idx", 2))]
        sig = {"clock": "clock", "state": fields, "inputs": [], "outputs": [],
               "layout": {"unused": [], "memories": {}}}
        binders = "".join(f" (q{i} : BitVec {w})" for i, (_, w) in enumerate(fields))
        types = " × ".join(f"BitVec {w}" for _, w in fields)
        results = ", ".join(f"BitVec.ofNat {w} 0" for _, w in fields)
        ref = f"def firrtl{binders} : {types} :=\n  ({results})"
        hw = ref.replace("firrtl", "hw")

        def prove(text):
            return boom_equiv.prove_initialization(sig, text, sig, ref, {}, self.root, build.lean)

        prove(hw)
        with self.assertRaisesRegex(ValueError, "constant BOOM"):
            prove(hw.replace("BitVec.ofNat 3 0", "q0", 1))
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                prove(hw.replace("BitVec.ofNat 3 0", "BitVec.ofNat 3 1", 1))
            self.assertIn(b"decide", err.exception.stdout + err.exception.stderr)


if __name__ == "__main__":
    unittest.main()
