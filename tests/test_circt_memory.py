"""Check packed SRAM writes in the Lean kernel without the large tile exports."""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from fabric_certificate import pages
from private_certificate import data
from private_next import layout
from verify_boom_soc import ROOT, compile_module


class MemoryTest(unittest.TestCase):
    def test_lane_priority_address_and_validity(self):
        # Three rows of two nibbles. The first row occupies the high byte.
        # Test the writes after decoding, then prove the packet law for arbitrary data.
        proof = """import CIRCTMemory
open BoomSRAM CIRCTSSA.Memory
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def s : Shape := ⟨3, 2, 2, 4, [0, 1, 0]⟩
def put (q lane : Nat) (enable : Bool) (addr data : Nat) :=
  write s ⟨fun _ => enable, fun _ => addr, fun _ => data⟩ q ⟨"", "", lane, ""⟩

def collide (a b c : Nat) :=
  put (put (put 0x123456 0 true 0 a) 1 true 0 b) 0 true 0 c

-- Writes to both siblings preserve the untouched rows. The third
-- assignment wins when the first and third hit the same cell.
example : collide 7 10 12 = 0xac3456 := by decide +kernel
example : collide 12 10 7 ≠ 0xac3456 := by decide +kernel
example : put (put 0x123456 0 true 0 7) 1 false 0 10 = 0x173456 := by decide +kernel
example : put 0x123456 0 true 2 7 = 0x123457 := by decide +kernel
example : put 0x123456 0 true 3 7 = 0x123456 := by decide +kernel
example : next s 0x123456 true 0xffff = 0 := by decide +kernel

-- The conventional row number 3 wraps to the out-of-range physical
-- index 3. A saturating subtract would corrupt the low row instead.
example : CIRCTSSA.denote #[] #[2, 3] ⟨.sub, 2, 0, 1, 0⟩ = 3 := by decide +kernel
example : inject 24 8 0x123456 3 0 = 0x123456 := by decide +kernel
example : inject 24 8 0x123456 0 0 ≠ 0x123456 := by decide +kernel
example : patch 4 4 0xabc 0x51 = 0xa1c := by decide +kernel

example (raw : Physical) (reset : Bool) (packet : Nat) (noise : Words) :
    next s (s.pack (image raw)).toNat reset packet =
      (s.pack (image (s.advance raw reset packet noise))).toNat :=
  advance s raw reset packet noise (by decide +kernel) (by decide +kernel)
"""
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            for name in (
                "RTLReplay",
                "RTLReset",
                "FabricReset",
                "CIRCTSSA",
                "CIRCTSlice",
                "CIRCTPrivate",
                "CIRCTTrace",
                "CIRCTPorts",
                "BoomSRAM",
                "BoomSRAMController",
                "CIRCTMemory",
                "CIRCTNext",
            ):
                compile_module(out, out, name, (ROOT / "formal" / (name + ".lean")).read_text())
            # Two dependent writes can collide. Both controls come from inputs.
            sig = {
                "inputs": [["a", 2], ["b", 2], ["en", 1], ["reset", 1], ["x", 8], ["y", 8]],
                "outputs": [],
                "state": [["r.Memory", 24], ["flag", 1]],
            }
            header = json.dumps(sig).encode() + b"\n"
            rows = b"""hw.array_inject 24 6 0 4
comb.mux 24 2 8 6
hw.array_inject 24 9 1 5
hw.constant 24 0 0 0
comb.mux 24 3 11 10
comb.and 1 2 7 0
outputs
12 13
"""
            opcodes = rows.replace(b"hw.array_inject", b"22").replace(b"comb.mux", b"11")
            opcodes = opcodes.replace(b"hw.constant", b"0").replace(b"comb.and", b"1")
            term, _ = data(header + rows, header + opcodes, {"r.Memory", "flag"})
            widths, stats = layout(header + rows, {"r.Memory"})
            self.assertEqual((widths, stats["memory_writes"]), ([8, 0], 2))
            with self.assertRaises(ValueError):
                layout(header + rows.replace(b"2 8 6", b"2 8 7"), {"r.Memory"})
            for invalid in (b"7", b"10", b"14"):
                with self.subTest(driver=invalid), self.assertRaisesRegex(ValueError, "scalar driver"):
                    layout(header + rows.replace(b"12 13", b"12 " + invalid), {"r.Memory"})
            proof = proof.replace("import CIRCTMemory", "import CIRCTNext")
            proof += f"""
open CIRCTSSA.Private
def graph : Design := {term}
def widths : FabricReset.Cert.Pages := {pages(widths, 19)}
def tick (a b en rst : Nat) :=
  (Next.edge graph widths #[0x123456,1] #[a,b,en,rst,0xab,0xcd]).2.toList
example : tick 1 1 1 0 = [0x12cd56,1] := by rfl
example : tick 1 0 1 0 = [0x12abcd,1] := by rfl
example : tick 1 3 0 0 = [0x123456,0] := by rfl
example : tick 1 1 1 1 = [0,1] := by rfl
example : (Next.decode graph 6 8 24 12).ok = true := by decide +kernel
example : (Next.decode graph 7 8 24 12).ok = false := by decide +kernel
example : (Next.decode graph 6 4 24 12).ok = false := by decide +kernel
example : (Next.decode graph 6 8 2 12).ok = false := by decide +kernel
example : (Next.driver graph 10).ok = false := by decide +kernel
"""
            # The fixture reduces array reads, including Init implementation
            # details that are private across explicit Lean module boundaries.
            test = out / "MemoryPackets.lean"
            test.write_text(proof)
            subprocess.run(
                [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean", "-DwarningAsError=true", test],
                check=True,
                env=dict(os.environ, LEAN_PATH=str(out.resolve()), LEAN_ABORT_ON_PANIC="1"),
            )


if __name__ == "__main__":
    unittest.main()
