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

    def test_command_parent_slot(self):
        # Change the source lookup only. Retain the expected enable operand
        # in p0 so a pass would mean the parent-net binding was ignored.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            proof = "BoomCommandHW.lean"
            source, count = re.subn(
                r'(?m)^(def s5 : Bank := ⟨\[\("_GEN_0",)(\d+)(\),)',
                lambda m: f"{m[1]}{int(m[2]) ^ 1}{m[3]}",
                (SOC / proof).read_text(),
            )
            self.assertEqual(count, 1)
            (work / proof).write_text(source)
            result = self.run_lean(work, proof)
            self.assertEqual(result.returncode, 1, result.stdout[:1000])
            self.assertRegex(
                result.stdout, r"group5\.all \(Bank\.check PrivateHW\.tile\) = true\nis false"
            )

    def test_writer_source_slot(self):
        # Use a real 32-bit source from the same module. The declaration
        # parser accepts it and the writer still has exactly one driver.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            proof = "BoomWriters.lean"
            for name in (proof, "firrtl.BoomTile.sv"):
                shutil.copyfile(SOC / name, work / name)
            tile = work / "hw.BoomTile.sv"
            data = (SOC / tile.name).read_bytes()
            before = b"s2_req_0_uop_inst <= fcClear ? '0 : (s1_req_0_uop_inst);"
            after = b"s2_req_0_uop_inst <= fcClear ? '0 : (s1_req_0_uop_debug_inst);"
            self.assertEqual(data.count(before), 1)
            tile.write_bytes(data.replace(before, after))
            result = self.run_lean(work, proof)
            self.assertEqual(result.returncode, 1, result.stdout[:1000])
            self.assertRegex(
                result.stdout,
                r"error: \(kernel\) declaration type mismatch, "
                r"'CIRCTSSA\.Writers\.hw\.batch(\d+)\.good' has type\s+true = true"
                r"\s+but it is expected to have type\s+Good PrivateHW\.tile true hw\.batch\1\b",
            )

    def test_shared_destination_hole(self):
        # Redirect one AXI write to a slot written again later. The
        # overwrite proof must catch the hole even with 30 writes left.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            proof = "BoomSharedWrites.lean"
            bus = (SOC / "BoomBusLink.lean").read_text()
            install = bus[bus.index("def install (s : Array Nat)"):bus.index("theorem installEq")]
            self.assertEqual(install.count("setIfInBounds 1200 "), 1)
            install = install.replace("setIfInBounds 1200 ", "setIfInBounds 1201 ")
            install = install.replace("def install ", "def broken ")
            install = install.replace("x : Registers", "x : BoomBus.Registers")
            source = (SOC / proof).read_text().replace("BoomBus.install", "broken")
            source = source.replace("theorem channels ", install + "theorem channels ")
            failure = source.index("    omega", source.index("theorem channels "))
            line = source.count("\n", 0, failure) + 1
            (work / proof).write_text(source)
            result = self.run_lean(work, proof)
            self.assertEqual(result.returncode, 1, result.stdout[:1000])
            self.assertIn(f"{proof}:{line}:4: error: omega could not prove", result.stdout)

    def check_platform_rejection(self, work, proof, obligation, result):
        # Printing a mismatch between two 90 KiB literals can exhaust
        # Lean's pretty-printer. Require failure at the writer theorem
        # and independently prove the negation on the same mutated bytes.
        path = work / proof
        source = path.read_text()
        equality = f": {obligation} = "
        self.assertEqual(source.count(equality), 1)
        line = source.count("\n", 0, source.index(equality)) + 1
        self.assertRegex(result.stdout, rf"{re.escape(proof)}:{line}:\d+: error:")
        path.write_text(source.replace(equality, f": {obligation} ≠ "))
        negative = self.run_lean(work, proof)
        self.assertEqual(negative.returncode, 0, negative.stdout[:1000])

    def test_selected_bytes(self):
        # Preserve all selectors, indentation and module boundaries. Each
        # mutation must reach the stated equality in the original proof.
        cases = [
            (
                "BoomSource", "hw", "BoomTile.sv", "rawHW.sequential",
                b"wire fcReset = reset | fcStart;", b"wire fcReset = reset & fcStart;",
            ),
            (
                "BoomElision", "hw", "BoomTile.sv", "original",
                b"aux_count == 2'h2 ?", b"aux_count == 2'h0 ?",
            ),
            (
                "BoomChannelsText", "firrtl", "BoomTile.sv", "rawRef.banks",
                b"Memory[R0_addr] & {{191{fcValid_0", b"Memory[R0_addr] | {{191{fcValid_0",
            ),
            (
                "BoomStatusText", "firrtl", "BoomTile.sv", "rawRef.rob",
                b"assign io_empty = empty;", b"assign io_empty = ~empty;",
            ),
            (
                "BoomFIFOText", "hw", "BoomTile.sv", "rawHW.outputs",
                b"auto_anon_out_c_bits_source = {1'h0, auto_anon_in_0_c_bits_source};",
                b"auto_anon_out_c_bits_source = {1'h1, auto_anon_in_0_c_bits_source};",
            ),
            (
                "BoomROBText", "firrtl", "BoomTile.sv", "rawRef2",
                b"automatic logic _GEN_2977 = _GEN_1554 | rob_val_2_31;",
                b"automatic logic _GEN_2977 = _GEN_1554 & rob_val_2_31;",
            ),
            (
                "BoomFabricSource", "hw", "NativeResponses.sv", "native",
                b"reading[tag] <= !(|wmask);", b"reading[tag] <= (|wmask);",
            ),
            (
                "BoomInboundText", "hw", "BoomTile.sv", "rawHW",
                b"assign auto_in_d_bits_sink = auto_out_d_bits_sink;",
                b"assign auto_in_d_bits_sink = auto_out_d_bits_source;",
            ),
            (
                "BoomMore", "hw", "BoomTile.sv", "rawHW",
                b"rob_head <= _GEN_2059;", b"rob_head <= rob_tail;",
            ),
            (
                "BoomBus", "hw", "NativeMemory.sv", "native",
                b"held <= winner;", b"held <= '0;",
            ),
            (
                "BoomManager", "hw", "NativeFabric.sv", "native",
                b"if (b_fire) b_sent_q <= 1;", b"if (b_fire) b_sent_q <= 0;",
            ),
            (
                "BoomDevices", "hw", "NativeDevices.sv", "native",
                b"irq_q <= wdata[8*word];", b"irq_q <= wdata[8*word+1];",
            ),
            (
                "BoomDevices", "hw", "NativePlatform.sv", "hwPlatform",
                b"present <= 1024'h0;", b"present <= 1024'h1;",
            ),
            (
                "BoomDevices", "firrtl", "NativePlatform.sv", "refPlatform",
                b"{1024{_GEN_8}} & 1024'h1", b"{1024{_GEN_8}} | 1024'h1",
            ),
            (
                "BoomReadSV", "hw", "BoomTile.sv", "rawNative",
                b"~_RW0_rmode_d0 ? (Memory[_RW0_raddr_d0] & {{22{fcValid_7",
                b"~RW0_wmode ? (Memory[_RW0_raddr_d0] & {{22{fcValid_7",
            ),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for side in ("hw", "firrtl"):
                for name in {case[2] for case in cases}:
                    shutil.copyfile(SOC / f"{side}.{name}", work / f"{side}.{name}")
            for module, side, name, obligation, before, after in cases:
                with self.subTest(module=module, side=side, source=name):
                    proof = f"{module}.lean"
                    shutil.copyfile(SOC / proof, work / proof)
                    tile = work / f"{side}.{name}"
                    data = tile.read_bytes()
                    self.assertEqual(data.count(before), 1)
                    tile.write_bytes(data.replace(before, after))
                    try:
                        result = self.run_lean(work, proof)
                        self.assertEqual(result.returncode, 1, result.stdout[:1000])
                        if name == "NativePlatform.sv":
                            self.check_platform_rejection(work, proof, obligation, result)
                            continue
                    finally:
                        tile.write_bytes(data)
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
