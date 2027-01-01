"""Adversarial reset and port tests against the verified 64-hart product."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from verify_boom_soc import ROOT, TOOLS, compile_module, open_tiles, soc_reset
from boom_wiring import packed


class SoCTest(unittest.TestCase):
    product = ROOT / "build/products/boom64-hw-reset"
    proof = ROOT / "build/native-hw/soc"

    def test_wiring(self):
        abi = json.loads((self.proof / "tile.json").read_text())
        src = (self.product / "NativeSystem.sv").read_text()
        opened = open_tiles(src, abi)
        self.assertNotIn("BoomTile", opened)
        for old, new in [
            ("10'd63", "10'd62"),
            ("auto_buffer_out_a_bits_data[31]", "auto_buffer_out_a_bits_data[30]"),
            ("auto_buffer_out_d_bits_denied[17]", "auto_buffer_out_d_bits_denied[18]"),
            ("mtip[10]", "msip[10]"),
            (".reset(reset)", ".reset(1'b0)"),
            ("tile_63 (", "tile_30 ("),
        ]:
            self.assertIn(old, src)
            with self.subTest(old=old), self.assertRaises(ValueError):
                open_tiles(src.replace(old, new, 1), abi)

    def test_lean_selectors(self):
        # Bypass open_tiles and present the kernel with an original instance
        # and a miswired one. Prove rejection of the second, so neither
        # a compiler error nor a failing external parser can pass this test.
        text = (self.product / "NativeSystem.sv").read_bytes().decode()
        block = text[text.index("  assign cpu_atomic[31]") : text.index("  assign cpu_atomic[32]")]
        wrong = block.replace("auto_buffer_out_a_bits_data[31]", "auto_buffer_out_a_bits_data[30]")
        self.assertNotEqual(block, wrong)
        source = f"""module
import PrivateBridge
open BoomSoC.Wiring BoomSRAM
set_option maxRecDepth 16000
example : [row false 31] = {packed([block])} ∧
    [row false 31] ≠ {packed([wrong])} := by decide +kernel

-- A disconnected reset is observable on the actual private graphs. Reduce
-- the graphs via the checked output equations, without running native code.
open CIRCTSSA.Private.Ports
def low (_ : Nat) := 0
def asserted (i : Nat) := if i == 28 then 1 else 0
example : observed PrivateHW.tile low ≠ observed PrivateHW.tile asserted := by
  rw [PrivateHW.outputs, PrivateHW.outputs]
  decide +kernel
example : observed PrivateFIRRTL.tile low ≠ observed PrivateFIRRTL.tile asserted := by
  rw [PrivateFIRRTL.outputs, PrivateFIRRTL.outputs]
  decide +kernel
"""
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Selectors.lean"
            path.write_text(source)
            paths = [self.proof, self.proof.parent / "command"]
            subprocess.run(
                [os.getenv("LEAN") or ROOT / ".tools/sail/lean/bin/lean", "-DwarningAsError=true", path],
                env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths))),
                check=True,
            )

    def test_render(self):
        root = ROOT / "cold/chipyard"
        for name, render in soc_reset.RENDER.items():
            if name == "NativePlatform.sv":
                continue
            original = (root / name).read_text()
            self.assertEqual(render(original), (self.product / name).read_text())
        with self.assertRaises(ValueError):
            soc_reset.memory((root / "NativeMemory.sv").read_text().replace("fault <= 0;", ""))

    @unittest.skipUnless(os.getenv("YOSYS"), "set YOSYS to compare shared RAM inference")
    def test_shared_inference(self):
        from boom_memory_inference import infer
        from native_hw import generator, native_system

        def memory(path):
            text = (path / "NativePlatform.sv").read_bytes()
            leaf = text[: text.index(b"endmodule") + len(b"endmodule")]
            return infer(os.environ["YOSYS"], {"lines_1024x146": leaf})

        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            shutil.copyfile(self.product / "bootrom.bin", folder / "bootrom.bin")
            bus = json.loads((self.product / "fabric.json").read_bytes())
            native_system.platform(folder, folder, bus, scala_backend=generator.Backend(folder, "hw-only"))
            self.assertEqual(memory(folder), memory(self.product))

    def test_actual_axi_regressions(self):
        # Re-import a real controller and two mutants. Check the negative
        # result in Lean as well, so a compiler failure cannot pass the test.
        src = (self.product / "NativeMemory.sv").read_text()
        cases = [
            src,
            soc_reset.once(src, "assign fault = !reset && fault_q;", "assign fault = fault_q;"),
            soc_reset.once(src, "      payload <= '{default:'0};\n", ""),
        ]
        module = """import FabricReset
meta import FabricReset
meta import RTLReset
meta import RTLReplay
open RTLReplay
"""
        for idx, source in enumerate(cases):
            result = subprocess.check_output(
                [
                    TOOLS / "circt-lean",
                    "--array-registers",
                    "--transition",
                    "--signature",
                    "--replay",
                    "NativeMemory",
                    "model",
                    "-",
                ],
                input=source,
                text=True,
            )
            sig, code = result.split("\n", 1)
            abi = json.loads(sig)
            ins, outs, state = [abi[k] for k in ("inputs", "outputs", "state")]
            port = outs.index(["fault", 1])
            pin = ins.index(["reset", 1])
            widths = " ".join(str(w) for _, w in state)
            module += f"""
def memory{idx} := decode #{[w for _, w in ins]} #{[w for _, w in outs]}
  "{widths}" {json.dumps(code)}
example : memory{idx}.isSome = true ∧
    FabricReset.check (memory{idx}.getD default) {pin} #[{port}] = {str(idx == 0).lower()} := by
  native_decide
"""
        with tempfile.TemporaryDirectory() as temp:
            compile_module(Path(temp), self.proof, "Mutations", module)


if __name__ == "__main__":
    unittest.main()
