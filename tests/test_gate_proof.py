"""Check the kernel terms, the rejection path, and the scope of BOOM gate replay."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from boom_axioms import Reader, audit
import boom_gate
import build


class GateTest(unittest.TestCase):
    def test_kernel(self):
        with TemporaryDirectory() as tmp, patch.dict(
            os.environ, FC_LEAN_MODULES="1", LEAN="", LEAN_SYSROOT="", LEAN_NUM_THREADS="1"
        ):
            root = Path(tmp)
            boom_gate.compile_prover(root, build.lean)
            build.lean(root, "Gates.lean", """import GateProof
meta import Lean.Elab.Tactic.Basic
open BitVec
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace Gates

theorem carry (x y : BitVec 5) : (x + y) - x = y := by gate_check
theorem compare (x y : BitVec 4) :
    ofBool (x.ult y) = ofBool (y.ule x ^^ true) := by gate_check
theorem packed (x y : BitVec 16) (c : Bool) :
    (bif c then x else y) = ((replicate 16 (ofBool c) &&& x) |||
      (replicate 16 (ofBool (c ^^ true)) &&& y)) := by gate_lanes
theorem stride (x : BitVec 8) (s : BitVec 2) :
    x >>> (s * 3) = x >>> ((s + s) + s) := by gate_shift
theorem signed (x : BitVec 8) (s : BitVec 1) :
    x.sshiftRight' s = (bif s.getLsbD 0 then ofBool (x.getLsbD 7) ++ x.extractLsb' 1 7 else x) := by
  gate_shift
theorem high (x : BitVec 8) (s : BitVec 8) :
    x <<< s = (bif s.extractLsb' 3 5 == 0#5 then x <<< s.extractLsb' 0 3 else 0#8) := by
  gate_shift

-- Each broken miter must fail inside the tactic. The final proofs use
-- hypotheses here only to allow the negative tests to compile.
example (x : BitVec 4) (h : x + 1#4 = x) : x + 1#4 = x := by
  fail_if_success gate_check
  exact h
example (x y : BitVec 4) (h : x ++ y = y ++ x) : x ++ y = y ++ x := by
  fail_if_success gate_lanes
  exact h
example (x : BitVec 6) (s : BitVec 8) (h : x <<< s = x <<< s.extractLsb' 0 3) :
    x <<< s = x <<< s.extractLsb' 0 3 := by
  fail_if_success gate_shift
  exact h
-- A claimed empty clause with no propagation justifying it cannot
-- discharge a goal, even if supplied as a successful solver result.
example : True := by
  run_tac
    let rejected ← try
      let _ ← GateProof.replay {} "1 0 0\\n"
      pure false
    catch _ => pure true
    unless rejected do throwError "accepted a missing LRAT conflict"
  trivial
end Gates
""", module=True)
            roots = ["Gates." + name for name in ("carry", "compare", "packed", "stride", "signed", "high")]
            report = audit(Reader(root), sorted(root.glob("*.olean")), roots, require_kernel=True)
            self.assertTrue(report["native_free"])

    def test_scope(self):
        self.assertTrue(boom_gate.enabled({"commands": {}}, boom_gate.LOGICAL))
        self.assertFalse(boom_gate.enabled({}, boom_gate.LOGICAL))
        self.assertFalse(boom_gate.enabled({"commands": {}}, {"hw": "changed"}))
        with self.assertRaisesRegex(ValueError, "missing BOOM gate banks"):
            boom_gate.apply([])
        with self.assertRaisesRegex(ValueError, "missing BOOM gate proof"):
            boom_gate.prove("theorem test : True := by trivial")
        before = "import Std\ntheorem t (x y : BitVec 2) : x = y := by\n"
        self.assertEqual(boom_gate.prove(before + "  all_goals bv_decide\n"),
                         "import GateProof\n" + before + "  all_goals gate_check\n")


if __name__ == "__main__":
    unittest.main()
