"""Check the kernel terms, the rejection path, and the scope of BOOM gate replay."""
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from boom_axioms import Reader, audit
import boom_gate
import boom_tail_bpd
import build


class GateTest(unittest.TestCase):
    def test_kernel(self):
        with TemporaryDirectory() as tmp, patch.dict(
            os.environ, FC_LEAN_MODULES="1", LEAN="", LEAN_SYSROOT="", LEAN_NUM_THREADS="1"
        ):
            root = Path(tmp)
            boom_gate.compile_prover(root, build.lean)
            build.lean(root, "Gates.lean", """import GateResolve
import GateReuse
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

theorem swept (x y : BitVec 8) (c : Bool) :
    (bif c then x else y) = ((replicate 8 (ofBool c) &&& x) |||
      (replicate 8 (ofBool (c ^^ true)) &&& y)) := by gate_sweep
theorem signedCompare (x y : BitVec 5) :
    ofBool (x.slt y) = ofBool ((x.msb ^^ y.msb) ^^ x.ult y) := by
  simp only [msb_eq_getLsbD_last]
  gate_sweep

theorem lowProduct (x y : BitVec 4) :
    ((x.setWidth 8) * (y.setWidth 8)).setWidth 4 = x * y := by gate_mul
theorem joined (x y : BitVec 6) : (x + y) - x = y := by gate_joint

theorem tableRead (x : BitVec 12) (s : BitVec 2) :
    (x >>> ((s.setWidth 4) * 3)).extractLsb' 0 3 =
      (bif s.getLsbD 1 then
        (bif s.getLsbD 0 then x.extractLsb' 9 3 else x.extractLsb' 6 3)
       else (bif s.getLsbD 0 then x.extractLsb' 3 3 else x.extractLsb' 0 3)) := by
  gate_index

theorem resolved (x y : BitVec 6) : (x + y) - x = y := by gate_resolve
-- Bypass sweeping so resolution must actually consume several wires.
theorem conflict (x y : Bool) :
    (((x || y) ^^ (y || x) ^^ true) = true → False) → False := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let target ← g.getType
    let some (_,e,_) := target.bindingDomain!.bindingDomain!.eq?
      | throwError "expected a Boolean equality"
    g.assign (← GateProof.Resolution.refute e #[])
    Lean.Elab.Tactic.replaceMainGoal []

theorem supported (x y : BitVec 4) : x + y = y + x := by gate_support
theorem reused (x y : BitVec 8) (c : Bool) :
    (bif c then x else y) = ((replicate 8 (ofBool c) &&& x) |||
      (replicate 8 (ofBool (c ^^ true)) &&& y)) := by gate_reuse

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
example (x y : BitVec 4) (h : x + y = x) : x + y = x := by
  fail_if_success gate_sweep
  fail_if_success gate_resolve
  fail_if_success gate_support
  fail_if_success gate_reuse
  exact h
example (x y z : BitVec 4) (h : x * y = x * z) : x * y = x * z := by
  fail_if_success gate_mul
  exact h
-- The narrow multiplication wraps, so using the wider index is invalid.
example (x : BitVec 12) (s : BitVec 2)
    (h : x >>> ((s.setWidth 3) * 3) = x >>> ((s.setWidth 4) * 3)) :
    x >>> ((s.setWidth 3) * 3) = x >>> ((s.setWidth 4) * 3) := by
  fail_if_success gate_index
  exact h
-- Force an incorrect cut, even when the search program would skip it.
example : True := by
  run_tac
    let rejected ← try
      let _ ← (GateProof.localProof (GateProof.bool false) (GateProof.bool true) {}).run {}
      pure false
    catch _ => pure true
    unless rejected do throwError "accepted an incorrect gate cut"
  trivial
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
-- Reject malformed, circular and out-of-range propagation traces.
example : True := by
  run_tac
    for bad in ["1 0 1 0", "1 0 0", "1 0 -2 0", "1 1 0 0", "1 0 2"] do
      let rejected ← try
        let _ ← GateProof.Resolution.reconstruct {} bad
        pure false
      catch _ => pure true
      unless rejected do throwError "accepted an invalid LRAT trace"
  trivial
end Gates
""", module=True)
            roots = ["Gates." + name for name in ("carry", "compare", "packed", "stride", "signed", "high",
                                                   "swept", "signedCompare", "lowProduct", "joined", "tableRead",
                                                   "resolved", "conflict", "supported", "reused")]
            report = audit(Reader(root), sorted(root.glob("*.olean")), roots, require_kernel=True)
            self.assertTrue(report["native_free"])

    def test_predictor_padding(self):
        code = ("noncomputable def hw (x : BitVec 1) := x\n"
                "noncomputable def firrtl (x : BitVec 1) := x\n"
                "theorem equal (x : BitVec 1) : hw x = firrtl x := by\n"
                "  all_goals bv_decide (timeout := 60)\n")
        for bim, command in [(True, "gate_resolve"), (False, "gate_sweep")]:
            result = boom_tail_bpd._swept_update(code, bim=bim)
            self.assertIn(code.split("  all_goals")[0], result)
            self.assertIn("all_goals " + command, result)
            self.assertEqual(bim, "bimPacket" in result)

    def test_cut_graph(self):
        planner = build.ROOT / ".tools/cold/gatecuts"
        good = b"Bool.false\nBool.xor 2 2\nb\n"
        result = subprocess.run([planner], input=good, capture_output=True, check=True)
        self.assertEqual(result.stdout.split()[:2], [b"1", b"0"])
        for bad in (b"", b"b\nb", b"Bool.false\nm 1 1", b"Bool.false\nBool.and 2 3\nb",
                    b"Bool.false\nBool.or 1 1", b"Bool.false\nBool.xor -1 1"):
            with self.subTest(bad=bad):
                self.assertNotEqual(subprocess.run([planner], input=bad, capture_output=True).returncode, 0)

    def test_proof_selection(self):
        # A proof substitution must preserve the definitions, hypotheses,
        # equality and all input names even for the largest banks.
        groups = {
            "gate_check": boom_gate._WHOLE, "gate_lanes": boom_gate._LANES,
            "gate_shift": boom_gate._SHIFTS, "gate_sweep": boom_gate._SWEEP,
            "gate_index": boom_gate._INDEXED, "gate_joint": boom_gate._JOINT,
            "gate_resolve": boom_gate._RESOLVE,
            "gate_support": boom_gate._SUPPORT,
            "gate_reuse": boom_gate._REUSE,
            "gate_mul": {"Core28"},
        }
        before = "import Std\ntheorem t (x y : BitVec 2) (e : x = y) : x = y := by\n"
        code = before + "  all_goals bv_decide\n"
        banks = [("BoomReadBank" + k, ["x"], ["y"], code)
                 for names in groups.values() for k in sorted(names)]
        self.assertEqual(len(banks), len({b[0] for b in banks}))
        untouched = ("Other", [], [], code)
        result = boom_gate.apply([*banks, untouched])
        self.assertEqual(result[-1], untouched)
        for (name, fields, pins, body), expected in zip(result, banks):
            self.assertEqual((name, fields, pins), expected[:3])
            tactic = next(cmd for cmd, names in groups.items() if name.removeprefix("BoomReadBank") in names)
            self.assertEqual(body.split("\n", 1)[1], before + "  all_goals " + tactic + "\n")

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
