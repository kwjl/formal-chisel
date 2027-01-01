"""Exercise the qualified CIRCT packet implementation by kernel reduction."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from verify_boom_soc import ROOT


class PacketTest(unittest.TestCase):
    def test_masked_rows(self):
        source = """module
import CIRCTOutbound
open CIRCTSSA.Memory BoomSRAM
open CIRCTSSA.Private
-- Swapping the address or data wire of the live queue cannot
-- satisfy the checked graph path, even when a command is disabled.
def planData : Next.Plan → Nat
  | .branch _ _ (.branch _ _ (.write _ _ _ _ x _) _) _ => x
  | _ => 0
example : ¬({PrivateHW.path2 with data := 28}).Checked PrivateHW.tile 11 191 := by
  intro h
  have bad := congrArg planData (PrivateHW.checkedPath2.plan.symm.trans h.plan)
  exact (by decide +kernel : planData (PrivateHW.path2.recipe 191) ≠ 28) bad
example : ¬({PrivateFIRRTL.path3 with addr := 28}).Checked PrivateFIRRTL.tile 15 175 := by
  intro h
  have bad := congrArg CIRCTSSA.Node.b (PrivateFIRRTL.checkedPath3.sub.symm.trans h.sub)
  exact (by decide +kernel : PrivateFIRRTL.path3.addr ≠ 28) bad
example : (Queue.request 4 0 1 1 0xd).apply 0xab = 0xad := by decide +kernel
example : (Queue.request 4 0 1 0 0xd).apply 0xab = 0xdb := by decide +kernel
example : (Queue.request 4 1 1 1 0xd).apply 0xab = 0 := by decide +kernel
example : (Queue.request 4 0 0 1 0xd).apply 0xab = 0xab := by decide +kernel

-- Three rows of three nibbles. Test the middle lane as well as both ends.
def shape : Shape := ⟨3, 2, 3, 4, [0, 1, 2]⟩
def sig (on : Bool) (row data : Nat) : Signals := ⟨fun _ => on, fun _ => row, fun _ => data⟩
def three (i : Signals) :=
  (emit shape i 0x123456789 shape.storage.writes).foldl CIRCTSSA.Private.Next.Write.apply 0x123456789
example : valid shape = true := by decide +kernel
example : valid { shape with order := [0,1,3] } = false := by decide +kernel
example : valid { shape with addressBits := 1 } = false := by decide +kernel
example : three (sig true 0 14) = 0xeee456789 := by decide +kernel
example : three (sig true 1 14) = 0x123eee789 := by decide +kernel
example : three (sig true 2 14) = 0x123456eee := by decide +kernel
example : three (sig true 3 14) = 0x123456789 := by decide +kernel
example : three (sig false 1 14) = 0x123456789 := by decide +kernel
example : (rowWrite shape (sig true 1 15) 0x123456789 ⟨"", "", 1, ""⟩).data = 0x4f6 := by decide +kernel
example : (rowWrite shape (sig true 1 15) 0x123456789 ⟨"", "", 0, ""⟩).data ≠ 0x4f6 := by decide +kernel
"""
        proof = ROOT / "build/native-hw"
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "PacketChecks.lean"
            file.write_text(source)
            paths = os.pathsep.join(map(str, [proof / "soc", proof / "command"]))
            subprocess.run(
                [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean", "-DwarningAsError=true", file],
                env=dict(os.environ, LEAN_PATH=paths, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1"),
                check=True,
            )


if __name__ == "__main__":
    unittest.main()
