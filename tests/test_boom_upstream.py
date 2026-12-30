"""Real sequential imports and hostile edits for the BOOM read composition."""

import hashlib
import json
import subprocess
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
import boom_equiv
import boom_upstream


PIPE = """module Pipe(input clk, reset, input [5:0] d, output [5:0] y);
  reg [5:0] a, c, later;
  reg [2:0] hi, lo;
  always @(posedge clk) begin
    a <= reset ? 6'd3 : {hi, lo};
    hi <= c[5:3];
    lo <= c[2:0];
    c <= later ^ a;
    later <= d;
  end
  assign y = a;
endmodule
module Top(input clk, reset, input [5:0] d, output [5:0] y);
  Pipe pipe(clk, reset, d, y);
endmodule"""


class ReadTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def prove(self, rtl, prior=None):
        (self.native / "Top.sv").write_text(rtl)
        (self.reference / "Top.sv").write_text(PIPE)
        a, x, h = hw_equiv._translate(self.native, "Top", "hw", layout=True)
        b, y, r = hw_equiv._translate(self.reference, "Top", "firrtl", layout=True)
        if prior is None:
            prior = {"count": 2, "removed": []}
        with patch.object(boom_upstream, "_audit", return_value=prior):
            boom_equiv.prove_outputs(a, x, b, y, {"hw": h, "firrtl": r}, self.root,
                                     build.lean, upstream=True)

    def test_feedback(self):
        self.prove(PIPE.replace("later ^ a", "a ^ later"))
        proof = (self.root / "BoomReadTrace.lean").read_text()
        self.assertIn("theorem three_edges", proof)
        self.assertIn("theorem trace", proof)
        self.assertIn("theorem upstream", proof)
        report = json.loads((self.root / "BoomReadTrace.json").read_text())
        self.assertEqual(list(report["updates"].values()), [["pipe.hi", "pipe.lo"]])
        self.assertEqual(list(report["next_updates"].values()), [["pipe.c"]])
        self.assertEqual(report["open_reads"], [["pipe.later", 6]])

    def test_historical_reset(self):
        prior = {"count": 3, "removed": [["old", 1]], "former_hw_sha256": "fixture",
                 "lets": [], "updates": ["(q &&& ~~~rst)"]}
        self.prove(PIPE, prior)
        self.assertIn("theorem allUpstream", (self.root / "BoomReadTrace.lean").read_text())
        prior["updates"] = ["(q ||| rst)"]
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                self.prove(PIPE, prior)
            self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_corrupt(self):
        run = subprocess.run
        for src, dst in (("c[2:0]", "~c[2:0]"), ("later ^ a", "later | a")):
            with self.subTest(edit=dst), patch("subprocess.run",
                    lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
                with self.assertRaises(subprocess.CalledProcessError) as err:
                    self.prove(PIPE.replace(src, dst))
                self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_audit_requires_exact_read_set(self):
        prior = {"removed": [["retired", 1]], "count": 2,
                 "sha256": hashlib.sha256(b'[["a",8],["retired",1]]').hexdigest()}
        model = SimpleNamespace(signature={"state": [["a", 8], ["b", 8]]}, results={"a": "", "b": ""})
        with patch("pathlib.Path.read_text", return_value=json.dumps(prior)):
            self.assertEqual(boom_upstream._audit(model, model, {"a"}), prior)
            with self.assertRaisesRegex(ValueError, "names or widths"):
                boom_upstream._audit(model, model, {"b"})
            model.results["retired"] = ""
            with self.assertRaisesRegex(ValueError, "eliminated"):
                boom_upstream._audit(model, model, {"a"})

    def test_restore(self):
        layout = {"native": 9, "reference": 5, "rows": 3, "fields": [(5, 0, 3), (1, 3, 2)]}
        text = "import Std.Tactic.BVDecide\n" + boom_upstream._restore("Memory", layout)
        build.lean(self.root, "Restore.lean", text, module=True, export=False)
        # Moving one retained field must break the round trip.
        edited = text.replace("BitVec.extractLsb' 3 2 y", "BitVec.extractLsb' 2 2 y")
        self.assertNotEqual(edited, text)
        run = subprocess.run
        with patch("subprocess.run", lambda *a, **kw: run(*a, **(kw | {"capture_output": True}))):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                build.lean(self.root, "Restore.lean", edited, module=True, export=False)
            self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)


if __name__ == "__main__":
    unittest.main()
