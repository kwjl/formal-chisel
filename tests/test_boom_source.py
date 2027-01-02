"""Mutate the original BOOM sources and recheck the staged kernel proofs."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SOC = Path(os.getenv("FC_BOOM_SOC", ROOT / "build/native-hw/soc")).resolve()
COMMAND = ROOT / "build/native-hw/command"
LEAN = os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean"


class SourceTest(unittest.TestCase):
    def run_lean(self, work, *args):
        return subprocess.run(
            [LEAN, "-s131072", "-DElab.async=false", "-DmaxRecDepth=64000", *args],
            cwd=work,
            env=dict(
                os.environ,
                LEAN_PATH=os.pathsep.join(map(str, (SOC, COMMAND))),
                LEAN_NUM_THREADS="1",
                LEAN_ABORT_ON_PANIC="1",
            ),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=90,
        )

    def test_memory_mutations(self):
        result = self.run_lean(SOC, ROOT / "formal/BoomMemoryMutations.lean")
        self.assertEqual(result.returncode, 0, result.stdout[:1000])

    def test_registered_address_slot(self):
        # Put the first synchronous read address one position after its
        # actual slot. The graph certificate must reject the change.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            proof = "BoomPipeLink.lean"
            source = (SOC / proof).read_text()
            pos = "⟨19, 18135, 5, false,"
            self.assertEqual(source.count(pos), 1)
            (work / proof).write_text(source.replace(pos, "⟨19, 18136, 5, false,"))
            result = self.run_lean(work, proof)
            self.assertEqual(result.returncode, 1, result.stdout[:1000])
            self.assertRegex(result.stdout, r"hw\.all \(check PrivateHW\.tile\) = true\nis false")

    def test_selected_bytes(self):
        # Preserve all selectors, indentation and module boundaries. Each
        # mutation must reach the stated equality in the original proof.
        cases = [
            (
                "BoomSource", "hw", "rawHW.sequential",
                b"wire fcReset = reset | fcStart;", b"wire fcReset = reset & fcStart;",
            ),
            (
                "BoomElision", "hw", "original",
                b"aux_count == 2'h2 ?", b"aux_count == 2'h0 ?",
            ),
            (
                "BoomChannelsText", "firrtl", "rawRef.banks",
                b"Memory[R0_addr] & {{191{fcValid_0", b"Memory[R0_addr] | {{191{fcValid_0",
            ),
            (
                "BoomStatusText", "firrtl", "rawRef.rob",
                b"assign io_empty = empty;", b"assign io_empty = ~empty;",
            ),
            (
                "BoomFIFOText", "hw", "rawHW.outputs",
                b"auto_anon_out_c_bits_source = {1'h0, auto_anon_in_0_c_bits_source};",
                b"auto_anon_out_c_bits_source = {1'h1, auto_anon_in_0_c_bits_source};",
            ),
            (
                "BoomROBText", "firrtl", "rawRef2",
                b"automatic logic _GEN_2977 = _GEN_1554 | rob_val_2_31;",
                b"automatic logic _GEN_2977 = _GEN_1554 & rob_val_2_31;",
            ),
            (
                "BoomFabricSource", "hw", "native",
                b"reading[tag] <= !(|wmask);", b"reading[tag] <= (|wmask);",
            ),
            (
                "BoomInboundText", "hw", "rawHW",
                b"assign auto_in_d_bits_sink = auto_out_d_bits_sink;",
                b"assign auto_in_d_bits_sink = auto_out_d_bits_source;",
            ),
            (
                "BoomMore", "hw", "rawHW",
                b"rob_head <= _GEN_2059;", b"rob_head <= rob_tail;",
            ),
            (
                "BoomBus", "hw", "native",
                b"held <= winner;", b"held <= '0;",
            ),
            (
                "BoomReadSV", "hw", "rawNative",
                b"~_RW0_rmode_d0 ? (Memory[_RW0_raddr_d0] & {{22{fcValid_7",
                b"~RW0_wmode ? (Memory[_RW0_raddr_d0] & {{22{fcValid_7",
            ),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for side in ("hw", "firrtl"):
                for name in ("BoomTile.sv", "NativeResponses.sv", "NativeMemory.sv"):
                    shutil.copyfile(SOC / f"{side}.{name}", work / f"{side}.{name}")
            for module, side, obligation, before, after in cases:
                with self.subTest(module=module):
                    proof = f"{module}.lean"
                    shutil.copyfile(SOC / proof, work / proof)
                    name = {"BoomFabricSource": "NativeResponses.sv",
                            "BoomBus": "NativeMemory.sv"}.get(module, "BoomTile.sv")
                    tile = work / f"{side}.{name}"
                    data = tile.read_bytes()
                    self.assertEqual(data.count(before), 1)
                    tile.write_bytes(data.replace(before, after))
                    try:
                        result = self.run_lean(work, proof)
                    finally:
                        tile.write_bytes(data)
                    self.assertEqual(result.returncode, 1, result.stdout[:1000])
                    # A parser error, missing module or timeout is not evidence
                    # that the kernel reduced the selected equality to false.
                    rejection = (
                        r"error: Tactic `decide` proved that the proposition\s+"
                        + re.escape(obligation)
                        + r" = [^\n]+\nis false"
                    )
                    self.assertRegex(result.stdout, rejection)

    def test_first_clear(self):
        # The independent structural reader must stop at the first block,
        # without elaborating the complete two-tile hierarchy.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            data = (SOC / "hw.BoomTile.sv").read_bytes()
            before = b"beatsLeft <= '0;"
            self.assertIn(before, data)
            tile = work / "hw.BoomTile.sv"
            tile.write_bytes(data.replace(before, b"beatsLeft <= '1;", 1))
            result = self.run_lean(
                work, "--run", ROOT / "formal/CheckBoomSource.lean", tile, SOC / "firrtl.BoomTile.sv"
            )
            self.assertEqual(result.returncode, 1, result.stdout[:1000])
            self.assertIn("malformed clear", result.stdout)
            self.assertIn("beatsLeft <= '1;", result.stdout)


if __name__ == "__main__":
    unittest.main()
