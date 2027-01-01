"""Check the BOOM bank inventory and adversarial graph-to-bank certificates."""

import json
import os
import subprocess
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

import private_deep
from verify_boom_soc import ROOT

from build import module_source

TILE = ROOT / "build/native-hw/command"
SOC = ROOT / "build/native-hw/soc"


def results(path):
    with path.open() as source:
        for line in source:
            if line.startswith("-- Ordered results "):
                yield json.loads(line.removeprefix("-- Ordered results "))


class DeepTest(unittest.TestCase):
    def test_closed_feedback(self):
        report = json.loads((TILE / "BoomFullTrace.json").read_text())
        pins, *immediate = results(TILE / "BoomOutputs.lean")
        self.assertEqual(pins, [name for name, _ in report["outputs"]])
        self.assertEqual(len(immediate), 8)
        banks = list(TILE.glob("BoomReadBank*.lean"))
        self.assertEqual(len(banks), 180)
        deep = []
        for bank in banks:
            (fields,) = results(bank)
            self.assertTrue(fields, bank.stem)
            if bank.stem in report["tail_updates"]:
                self.assertEqual(fields, report["tail_updates"][bank.stem])
            deep.extend(fields)
        state = deep + [field for bank in immediate for field in bank]
        expected = set(report["initial_fields"]).union(*report["tail_updates"].values())
        self.assertEqual(len(state), report["closed_fields"])
        self.assertEqual(len(state), 17290)
        self.assertEqual(len(state), len(set(state)), "multiple banks drive the same feedback slot")
        self.assertEqual(set(state), expected)
        memories = set(report["sram_instances"])
        self.assertEqual(len(memories.intersection(deep)), 93)
        self.assertEqual(len(memories.intersection(state)), 96)

    def check_bank(self, side, graph, name, *, reject=False):
        self.check_source(private_deep.bank(TILE, side, graph, name), reject=reject)

    def check_source(self, proof, *, reject=False):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Candidate.lean"
            file.write_text(module_source(proof, compact=False))
            result = subprocess.run(
                [
                    os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
                    "-DwarningAsError=true",
                    "-DElab.async=false",
                    file,
                ],
                env=dict(
                    os.environ,
                    LEAN_PATH=os.pathsep.join(map(str, [SOC, TILE])),
                    LEAN_NUM_THREADS="1",
                    LEAN_ABORT_ON_PANIC="1",
                ),
                check=False,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
        if reject:
            self.assertNotEqual(result.returncode, 0, "invalid candidate accepted")
            self.assertIn("(kernel)", result.stdout)
        else:
            self.assertEqual(result.returncode, 0, result.stdout)

    def test_row_layout_and_physical_slot(self):
        # Changing the padding alignment preserves the type. A single high
        # bit of the first retained field witnesses the wrong projection.
        self.check_source("""import CIRCTComplete
open CIRCTSSA.Private BoomFullTrace
example : Projected.Layout 16 14 12 PrivateMap.row9 Ram9.project :=
  PrivateHW.rowMap9
example : ¬ Projected.Layout 16 14 12 (fun x => x.extractLsb' 0 12) Ram9.project := by
  intro h
  have diff := h.atRow 4 0 (by decide)
  exact (by decide +kernel : (Ram9.project 4).extractLsb' 0 12 ≠
    ((4 : BitVec 224).extractLsb' 0 14).extractLsb' 0 12) diff

-- Identically sized memories cannot silently share an input.
example (q : RawState) :
    BitVec.extractLsb' 1439 380 (materialize q.1 (visible q.2)).1.2.1 =
      ramShape0.pack (BoomSRAM.image (q.2 0)) :=
  PrivateHW.snapshot0 q

-- Both queues have 380 bits. Only slot 0 has its enable set.
def tagged : State :=
  ((updateImage, (BitVec.ofNat 1819 (2^1439), supplyImage.2)), advanceImage, feedImage)
example : ((slots.get 0).2 tagged, (slots.get 7).2 tagged) = (1, 0) := by decide +kernel
""")

    def test_kernel_rejects_substitutions(self):
        for side in ("hw", "firrtl"):
            with self.subTest(side=side):
                self.check_substitutions(side)

    def check_substitutions(self, side):
        graph = private_deep.graph(TILE, side)
        sig, rows, indices, regs, memories = graph

        # Keep the 128-bit next-state expression but attach it to its neighbor's pin.
        cache = "BoomReadBankCache9"
        self.check_bank(side, graph, cache)
        first, second = "dcache.mshrs.lb_0_0", "dcache.mshrs.lb_0_1"
        _, width, root = regs[first]
        slot, other_width, other_root = regs[second]
        self.assertEqual(width, other_width)
        self.assertNotEqual(root, other_root)
        changed = {**regs, first: (slot, width, root)}
        self.check_bank(side, (sig, rows, indices, changed, memories), cache, reject=True)

        # Keep all three enables and addresses, but reuse a neighboring 20-bit payload.
        register_file = "BoomReadBankDeep9"
        self.check_bank(side, graph, register_file)
        memory = memories["core.immregfile.regfile_ext.Memory"]
        (enable, addr, _, low), (_, _, data, high), last = memory.controls
        self.assertNotEqual(low, high)
        changed = replace(memory, controls=[(enable, addr, data, high), memory.controls[1], last])
        self.check_bank(
            side, (sig, rows, indices, regs, {**memories, memory.name: changed}), register_file, reject=True
        )


if __name__ == "__main__":
    unittest.main()
