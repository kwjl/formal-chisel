"""Check malformed transports and actual BOOM artifact mutations, off the cold path."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import flat_graphs
from flat_graphs import ROOT

SOC = ROOT / "build/native-hw/soc"
TILE = ROOT / "build/native-hw/command"


class GraphFileTest(unittest.TestCase):
    def test_kernel(self):
        # A compact malformed fixture for each framing failure. Six empty
        # fields are the only legal encoding of the empty graph.
        source = """module
import GraphWire
import all Init.Data.Array.Basic
import all Init.Data.Array.Lemmas
import all Init.Data.UInt.Basic
open CIRCTSSA
def bad (data : Array UInt8) := (Wire.decode ⟨data⟩).isNone
example : bad #[0,0,0,0,0] = true := by decide +kernel
example : bad #[0,0,0,0,0,0,0] = true := by decide +kernel
example : bad #[128,0,0,0,0,0,0] = true := by decide +kernel
example : bad #[0,0,0,0,0,128] = true := by decide +kernel
example : bad #[0,0,0,0,0,0] = false := by decide +kernel
example : Wire.name (Wire.tag .ugt) = .ugt := rfl
example : Wire.name (Wire.tag .sgt) = .sgt := rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Malformed.lean"
            file.write_text(source)
            subprocess.run(
                [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean", file], check=True,
                env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (SOC, TILE)))),
            )

    def test_mutations(self):
        # Run the very same Lean command as the audit. Require the precise
        # rejection, not just a compiler failure or missing input file.
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            tile = out / "tile"
            tile.mkdir()
            for src, dest in [(TILE, tile), (SOC, out)]:
                for p in src.iterdir():
                    if p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir")):
                        (dest / p.name).symlink_to(p)
            ssa = (TILE / "hw.ssa").read_bytes()
            fcg = (SOC / "TileHW.fcg").read_bytes()
            rtl = (SOC / "TileHW.sv").read_bytes()
            sig, op, rest = ssa.split(b"\n", 2)
            fields = op.split()
            fields[2] = str(int(fields[2]) ^ 1).encode()
            changed = b"\n".join([sig, b" ".join(fields), rest])
            corrupt = fcg[:-1] + bytes([fcg[-1] ^ 1])
            altered = rtl.replace(b"assign o0 = n", b"assign o0 = ~n", 1)
            self.assertNotEqual(altered, rtl)
            for text, data, sv, error in (
                (changed, fcg, rtl, "SSA differs from the theorem's graph"),
                (ssa, corrupt, rtl, "stale or corrupt graph"),
                (ssa, fcg, altered, "RTL rendering differs"),
            ):
                with self.subTest(error=error):
                    (tile / "hw.ssa").write_bytes(text)
                    (out / "TileHW.fcg").write_bytes(data)
                    (out / "TileHW.sv").write_bytes(sv)
                    with self.assertRaises(subprocess.CalledProcessError) as caught:
                        flat_graphs.check(out, tile, capture_output=True)
                    self.assertIn(error, caught.exception.stderr + caught.exception.stdout)


if __name__ == "__main__":
    unittest.main()
