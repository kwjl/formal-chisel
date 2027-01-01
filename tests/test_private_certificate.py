"""Kernel-check independent private SSA exports and adversarial liveness masks."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from fabric_certificate import pages
import private_certificate as cert
from verify_boom_soc import ROOT, compile_module


HEADER = json.dumps({
    "inputs": [["x", 32]],
    "state": [["saved", 32], ["scratch", 32]],
    "outputs": [["greater", 1], ["data", 32]],
}).encode() + b"\n"
# Slots 0..2 hold x, saved and scratch. Slot 3 uses the sparse literal
# table. Signed x > saved must lower to saved < x. Scratch alone is dead.
NAMED = HEADER + b"""hw.constant 32 1048576 0 0
comb.icmp.sgt 1 0 1 32
comb.mux 32 4 0 3
comb.xor 32 5 1 0
comb.add 32 2 0 0
outputs
4 5 6 7
"""
REPLAY = HEADER + b"""0 32 1048576 0 0
18 1 1 0 32
11 32 4 0 3
3 32 5 1 0
4 32 2 0 0
outputs
4 5 6 7
"""
MASK = [1, 1, 0, 1, 1, 1, 1, 0]


def reject(name, term, field, index):
    # Prove the contradiction against the actual Checked field, without
    # counting unrelated Lean errors as successful negative tests.
    if field in ("widths", "pins"):
        required = f"congrArg (fun p : Pages => p.read 19 {index}) ok.{field}"
    else:
        required = f"ok.{field} {index} (by decide +kernel) (by decide +kernel)"
    return f"""
noncomputable def {name} : Design := {term}
theorem {name}Rejected : ¬ {name}.Checked := by
  intro ok
  exact absurd ({required}) (by decide +kernel)
example : ¬ {name}.Certified := fun h => {name}Rejected h.1
"""


class PrivateCertificateTest(unittest.TestCase):
    def test_packing_and_feedback(self):
        sig, ops, pins = cert.parse(NAMED, True)
        self.assertEqual(cert.witness(sig, ops, pins, {"saved"}), MASK)
        for named, target, feedback in [
            (NAMED, REPLAY, {"missing"}),
            (NAMED, REPLAY.replace(b"4 5 6 7", b"4 5 6"), {"saved"}),
            (NAMED, REPLAY.replace(b"18 1 1 0 32", b"26 1 0 1 32"), {"saved"}),
            (NAMED, REPLAY.replace(b"11 32 4", b"11 32 524288"), {"saved"}),
            (NAMED, REPLAY.replace(b"scratch", b"other"), {"saved"}),
        ]:
            with self.subTest(target=target, feedback=feedback), self.assertRaises(ValueError):
                cert.data(named, target, feedback)

    def test_private_trace_and_rejections(self):
        term, stats = cert.data(NAMED, REPLAY, {"saved"})
        self.assertEqual(stats, dict(inputs=1, state=2, outputs=2, operations=5,
                                     live_operations=4, live_state=1))
        source = "import CIRCTTrace\nimport Fixture\n" + cert.context("Fixture") + """
example : tile.Checked := checked
theorem certified : tile.Certified := Design.certify checked

-- The first x represents -1. The second exceeds the updated saved value.
-- Different scratch contents cannot affect the outputs of either cycle.
def samples : List (Array Nat) := [#[4294967295], #[1048580]]
def expected : List (Array Nat) := [#[0,1048576], #[1,1048580]]
theorem replay : trace (RTLReplay.step tile.program) #[0,0] samples = expected := by
  rw [← show CIRCTSSA.run tile.graph = RTLReplay.step tile.program from
    funext fun s => funext (Design.linked checked s)]
  rfl
example : trace (CIRCTSSA.run tile.project) #[0,42] samples = expected := by
  have related : tile.Related #[0,0] #[0,42] := by
    refine ⟨rfl, rfl, ?_⟩
    intro j live
    match j with
    | 0 => rfl
    | 1 => exact absurd live (by decide +kernel)
    | j + 2 => simp [getElem!_def]
  have sizes : ∀ u ∈ samples, u.size = tile.inputs.size := by simp [samples, tile]
  exact (certified.2.2.2 _ _ _ related sizes).symm.trans replay
"""
        # Corrupt one bit after computing the witness, independently of
        # both exports. Check closure and the required register update.
        for name, cut, field, index in [
            ("missingState", 1, "steps", 4),
            ("missingMuxInput", 3, "steps", 5),
            ("missingOutput", 5, "yields", 1),
            ("missingFeedback", 6, "yields", 2),
        ]:
            mask = MASK.copy()
            mask[cut] = 0
            source += reject(name, f"{{ tile with mask := {pages(mask, 1)} }}", field, index)

        for name, named, replay, field, index in [
            # A same-width, live pin substitution can pass checkPin alone.
            ("changedPin", NAMED, REPLAY.replace(b"4 5 6 7", b"4 1 6 7"), "pins", 1),
            ("wrongWidth", NAMED, REPLAY.replace(b"3 32 5", b"3 31 5"), "widths", 6),
            ("unswapped", NAMED, REPLAY.replace(b"18 1 1 0", b"18 1 0 1"), "steps", 4),
            ("changedLiteral", NAMED.replace(b"1048576", b"1048577"), REPLAY, "steps", 3),
            ("zeroWidth", NAMED.replace(b'"scratch", 32', b'"scratch", 0'),
             REPLAY.replace(b'"scratch", 32', b'"scratch", 0'), "initial", 2),
            # Identical tables and a closed mask cannot justify a cycle.
            ("forward", NAMED.replace(b"4 0 3", b"4 0 6"), REPLAY.replace(b"4 0 3", b"4 0 6"), "steps", 5),
        ]:
            mutant, _ = cert.data(named, replay, {"saved"})
            source += reject(name, mutant, field, index)
        source += "\nend Fixture\n"

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            for name in ("RTLReplay", "RTLReset", "FabricReset", "CIRCTSSA",
                         "CIRCTSlice", "CIRCTPrivate", "CIRCTTrace"):
                compile_module(out, out, name, (ROOT / "formal" / (name + ".lean")).read_text())
            with patch.object(cert, "PARTS", 1):
                cert.compile_private(compile_module, out, out, "Fixture", term, stats)
            compile_module(out, out, "PrivateMutants", source)


if __name__ == "__main__":
    unittest.main()
