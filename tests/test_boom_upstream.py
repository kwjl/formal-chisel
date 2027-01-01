"""Real sequential imports and hostile edits for the BOOM read composition."""

import hashlib
import json
import os
import threading
import subprocess
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import test_hw_equiv
from test_hw_equiv import build, hw_equiv
import boom_equiv
import boom_complete
import boom_deep
import boom_upstream


PIPE = """module Pipe(input clk, reset, input [5:0] d, output [5:0] y);
  reg [5:0] a, c, later, far;
  reg [2:0] hi, lo;
  always @(posedge clk) begin
    a <= reset ? 6'd3 : {hi, lo};
    hi <= c[5:3];
    lo <= c[2:0];
    c <= later ^ a;
    later <= far;
    far <= d;
  end
  assign y = a;
endmodule
module Top(input clk, reset, input [5:0] d, output [5:0] y);
  Pipe core(clk, reset, d, y);
endmodule"""


def capture_diagnostics(*args, _run=subprocess.run, **kwargs):
    # The axiom reader streams JSON to its own file. Only capture unredirected
    # commands, including Lean's diagnostics on the deliberately broken RTL.
    if "stdout" not in kwargs and "stderr" not in kwargs:
        kwargs["capture_output"] = True
    return _run(*args, **kwargs)


class ReadTest(unittest.TestCase):
    setUp = test_hw_equiv.HWEquivalenceTest.setUp

    def prove(self, rtl, prior=None, *, complete=False):
        (self.native / "Top.sv").write_text(rtl)
        (self.reference / "Top.sv").write_text(PIPE)
        a, x, h = hw_equiv._translate(self.native, "Top", "hw", layout=True)
        b, y, r = hw_equiv._translate(self.reference, "Top", "firrtl", layout=True)
        if prior is None:
            prior = {"count": 2, "removed": []}
        with patch.object(boom_upstream, "_audit", return_value=prior):
            boom_equiv.prove_outputs(a, x, b, y, {"hw": h, "firrtl": r}, self.root,
                                     build.lean, upstream=True, complete=complete)

    def test_feedback(self):
        self.prove(PIPE.replace("later ^ a", "a ^ later"))
        proof = (self.root / "BoomReadTrace.lean").read_text()
        self.assertIn("theorem three_edges", proof)
        self.assertIn("theorem four_edges", proof)
        self.assertIn("theorem deeper_reads", proof)
        self.assertIn("theorem trace", proof)
        self.assertIn("theorem upstream", proof)
        report = json.loads((self.root / "BoomReadTrace.json").read_text())
        self.assertEqual(list(report["updates"].values()), [["core.hi", "core.lo"]])
        self.assertEqual(list(report["next_updates"].values()), [["core.c"]])
        self.assertEqual(list(report["deep_updates"].values()), [["core.later"]])
        self.assertEqual(report["open_reads"], [["core.far", 6]])

    def test_fixed_point(self):
        self.prove(PIPE, complete=True)
        report = json.loads((self.root / "BoomFullTrace.json").read_text())
        self.assertEqual(report["open_reads"], [])
        self.assertEqual(report["closed_fields"], 6)
        self.assertEqual(list(report["tail_updates"].values()), [["core.far"]])
        proof = (self.root / "BoomFullTrace.lean").read_text()
        self.assertIn("theorem closedTrace", proof)
        with patch("subprocess.run", capture_diagnostics):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                self.prove(PIPE.replace("far <= d", "far <= ~d"), complete=True)
            self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_unpaired_feedback(self):
        edited = PIPE.replace("reg [5:0] a", "reg [5:0] unseen, a").replace(
            "far <= d;", "unseen <= d; far <= unseen;")
        with self.assertRaisesRegex(ValueError, "unmatched feedback.*core.unseen"):
            self.prove(edited, complete=True)

    def test_lost_feedback_bank(self):
        with patch.object(boom_complete, "_prepare", return_value=[]):
            with self.assertRaisesRegex(ValueError, "missing, duplicate"):
                self.prove(PIPE, complete=True)

    def test_deep_interface(self):
        model = SimpleNamespace(signature={"state": [["a", 8], ["b", 8]]})
        prior = {"count": 1, "sha256": hashlib.sha256(b'[["a",8]]').hexdigest()}
        boom_upstream.check_deep_interface(model, {"a"}, prior)
        for names in (set(), {"b"}, {"a", "b"}):
            with self.assertRaisesRegex(ValueError, "depth-four"):
                boom_upstream.check_deep_interface(model, names, prior)
        model.signature["state"][0][1] = 7
        with self.assertRaisesRegex(ValueError, "depth-four"):
            boom_upstream.check_deep_interface(model, {"a"}, prior)

    def test_factoring_preserves_original_goal(self):
        def change(native, ref, mapping, fields, digests):
            return boom_deep._prepare_banks(
                native, ref, mapping, fields, digests, lambda _: "fixture", "Test",
                factor=lambda *args: args[2].replace(" = firrtl ", " = hw ", 1))
        with patch.object(boom_deep, "_prepare", change):
            with self.assertRaises(ValueError):
                self.prove(PIPE)

    def test_bounded_gate_proofs(self):
        # A small bank can pass an outstanding gate proof even when several
        # other large banks are queued. Every update still gets a reset proof.
        seen, active = [], threading.Lock()
        ready = threading.Event()

        def check(_, name, code, **options):
            if code == "gate_resolve":
                self.assertTrue(active.acquire(blocking=False))
                self.assertTrue(ready.wait(timeout=10))
                active.release()
            if code == "small":
                ready.set()
            seen.append(name)

        banks = [(f"Bank{i}", [], [], "gate_resolve" if i else "small") for i in range(5)]
        with patch.dict(os.environ, FC_LEAN_JOBS="3", FC_BOOM_GATE_JOBS="1", FC_BOOM_AXIOMS="0"):
            boom_upstream._check(banks, self.root, check,
                                 followup=lambda m: ("Clear" + m[0], [], [], "reset"))
        self.assertCountEqual(seen, [prefix + b[0] + ".lean" for prefix in ("", "Clear") for b in banks])

    def test_historical_reset(self):
        prior = {"count": 3, "removed": [["old", 1]], "former_hw_sha256": "fixture",
                 "lets": [], "updates": ["(q &&& ~~~rst)"]}
        self.prove(PIPE, prior)
        self.assertIn("theorem allUpstream", (self.root / "BoomReadTrace.lean").read_text())
        prior["updates"] = ["(q ||| rst)"]
        with patch("subprocess.run", capture_diagnostics):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                self.prove(PIPE, prior)
            self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)

    def test_corrupt(self):
        for src, dst in (("c[2:0]", "~c[2:0]"), ("later ^ a", "later | a"),
                         ("later <= far", "later <= ~far")):
            with self.subTest(edit=dst), patch("subprocess.run", capture_diagnostics):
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
        with patch("subprocess.run", capture_diagnostics):
            with self.assertRaises(subprocess.CalledProcessError) as err:
                build.lean(self.root, "Restore.lean", edited, module=True, export=False)
            self.assertIn(b"counterexample", err.exception.stdout + err.exception.stderr)


if __name__ == "__main__":
    unittest.main()
