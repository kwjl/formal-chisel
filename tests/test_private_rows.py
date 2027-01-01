"""Adversarial kernel checks for private SRAM bindings on both normalized graphs."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import private_rows
from verify_boom_soc import ROOT

TILE = ROOT / "build/native-hw/command"
SOC = ROOT / "build/native-hw/soc"


class RowTest(unittest.TestCase):
    def test_graph_and_packet(self):
        source = """module
import PrivateHWLinks
import PrivateFIRRTLLinks
open CIRCTSSA.Private CIRCTSSA.Private.Row
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

-- Masked writes to one row must compose in order and preserve the other rows.
def s : BoomSRAM.Shape := ⟨3, 2, 2, 4, [0, 1]⟩
example : (CIRCTSSA.Memory.packet s 0x123456 false 10425).apply 0x123456 = 0xa73456 := by
  have h := decode2 s false 0x123456 true 0 7 0 true 0 10 1 (by decide +kernel) rfl
  exact h.symm.trans (by decide +kernel)
example : run s false 0x123456 [⟨true,0,7,0⟩, ⟨true,0,10,0⟩] = 0x1a3456 := by decide +kernel
example : run s true 0x123456 [⟨true,0,7,0⟩, ⟨true,0,10,1⟩] = 0 := by decide +kernel
example : run s false 0x123456 [⟨true,3,7,0⟩, ⟨false,1,10,1⟩] = 0x123456 := by decide +kernel
"""
        for side, namespace in private_rows.BACKENDS:
            sites, sig, ops = private_rows.sites(TILE, side)
            self.assertEqual(len({s.slot for s in sites}), 96)
            self.assertEqual(sum(len(s.controls) for s in sites), 339)
            self.assertEqual(sum(s.lanes > 1 for s in sites), 61)
            site = sites[21]
            self.assertEqual(site.order, [0, 1])
            base = len(sig["state"]) + len(sig["inputs"])
            (_, first), (_, last) = site.writes
            (_, _, _, low), (_, _, _, high) = site.controls
            _, _, _, _, concat = ops[last - base]
            # Reject two plausible, width-preserving corruptions at the actual L1D array.
            source += f"""
namespace {namespace}
example : (tile.named.node {last}).a = {site.intermediate[0]} ∧
          (tile.named.node {last}).a ≠ {site.old} ∧
          (tile.named.node {first}).a = {site.old} := by decide +kernel
example : (tile.named.node {last}).c = {concat} ∧
          (tile.named.node {concat}).a = {high} ∧
          (tile.named.node {concat}).a ≠ {low} := by decide +kernel
end {namespace}
"""
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "RowChecks.lean"
            file.write_text(source)
            paths = os.pathsep.join(map(str, [SOC, TILE]))
            subprocess.run(
                [
                    os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean",
                    "-DwarningAsError=true",
                    file,
                ],
                env=dict(
                    os.environ,
                    LEAN_PATH=paths,
                    LEAN_NUM_THREADS="1",
                    LEAN_ABORT_ON_PANIC="1",
                ),
                check=True,
            )


if __name__ == "__main__":
    unittest.main()
