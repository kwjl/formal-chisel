"""Check reset time, typed independent cuts and mutation sensitivity."""

import json
import subprocess
import unittest
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
from boom_equiv import Transition
from reset_trace import reset_miter


RTL = """module Top(input clk, reset, load, input [3:0] d, output [3:0] y);
  reg [3:0] a, b;
  always @(posedge clk) begin
    if (reset) a <= 4'h5;
    else if (load) a <= d;
    b <= a;
  end
  assign y = b;
endmodule"""


class ResetTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def pair(self, rtl=RTL):
        def model(folder, src, name):
            (folder / "Top.sv").write_text(src)
            sig, body, _ = hw_equiv._translate(folder, "Top", name, layout=True)
            return Transition(sig, body, name)

        return model(self.native, rtl, "hw"), model(self.reference, RTL, "firrtl")

    def proof(self, pair, reset=(1, 0), **kw):
        code = reset_miter(*pair, ["y"], reset, {}, **kw)
        build.lean(self.root, "ResetTest.lean", code, module=True, export=False)
        return code

    def reject(self, *args, **kwargs):
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                self.proof(*args, **kwargs)
            self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_exact_depth(self):
        pair = self.pair(RTL.replace("4'h5", "d"))
        self.proof(pair, (1,))
        self.reject(pair)
        # With a synchronous reset the initial content of a is immaterial
        # after the second edge. Altering the data input affects edge three.
        pair = self.pair(RTL.replace("a <= d", "a <= ~d"))
        self.proof(pair)
        self.reject(pair, (1, 0, 0))

    def test_independent_cuts(self):
        pair = self.pair()
        self.reject(pair, cut=lambda name: name == "a")
        code = self.proof(pair)
        args = json.loads(next(row.split("cuts ", 1)[1] for row in code.splitlines()
                               if row.startswith("-- Initial state,")))
        self.assertTrue(any(k[0] == "cut" for k in args))

    def test_unchecked_abi(self):
        pair = self.pair()
        for invalid in ([], [0], [1, 2]):
            with self.assertRaisesRegex(ValueError, "reset sequence"):
                self.proof(pair, invalid)
        pair[0].signature["let_widths"].append(1)
        with self.assertRaises(ValueError):
            self.proof(pair)


if __name__ == "__main__":
    unittest.main()
