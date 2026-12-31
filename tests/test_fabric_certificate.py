"""Regress the kernel checker and packed-to-decimal cross-check independently."""

from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from fabric_certificate import literal
from verify_boom_soc import ROOT, compile_module


SIG = {
    "inputs": [["reset", 1], ["x", 32]],
    "state": [["saved", 32]],
    "outputs": [["fault", 1], ["reply", 32]],
}
# A wide reset constant outside a 17-bit operand field, followed by a
# clearing mux and a constant fault pin. Outputs precede next registers.
PROGRAM = b"0 32 1048576 0 0\n11 32 0 3 1\n0 1 0 0 0\noutputs\n5 4 4\n"


class CertificateTest(unittest.TestCase):
    def test_compact_operand_limits(self):
        for mutation in (b"24 1 0 0 0", b"0 524288 0 0 0", b"23 32 131072 0 0", b"1 1 -1 0 0"):
            with self.subTest(op=mutation), self.assertRaises(ValueError):
                literal(SIG, PROGRAM.replace(b"0 1 0 0 0", mutation))

    def test_kernel_and_decoder(self):
        source = """import FabricReset
meta import FabricReset
open FabricReset.Cert
"""
        # Even a change affecting only active cycles must fail the exact
        # decimal comparison, despite satisfying the reset certificate.
        for name, code, accepted in [
            ("original", PROGRAM, True),
            ("active", PROGRAM.replace(b"0 3 1", b"0 3 2"), True),
            ("feedback", PROGRAM.replace(b"5 4 4", b"5 4 2"), False),
            ("payload", PROGRAM.replace(b"5 4 4", b"5 1 4"), False),
            ("forward", PROGRAM.replace(b"0 3 1", b"0 3 4"), False),
            ("width", PROGRAM.replace(b"0 3 1", b"0 3 0"), False),
        ]:
            source += f"""
def {name} : Source :=
  ⟨{literal(SIG, code)}, #[1,32], #[1,32], 1, 3, 0, #[0,1]⟩
example : {name}.valid = {str(accepted).lower()} := by decide +kernel
#guard sameReplay {name} "32" (include_str "test.ops") == {str(name == "original").lower()}
"""
        source += """
example : FabricReset.check original.replay 0 #[0,1] = true :=
  Source.sound (s := original) (by decide +kernel)
#guard !sameReplay original "31" (include_str "test.ops")
"""
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            # Build the production Lean checker from source. No BOOM product
            # or precompiled proof is needed to exercise malformed streams.
            for name in ("RTLReplay", "RTLReset", "FabricReset"):
                compile_module(out, out, name, (ROOT / "formal" / (name + ".lean")).read_text())
            target = out / "test.ops"
            target.write_bytes(PROGRAM)
            compile_module(out, out, "KernelMutants", source)
            target.write_bytes(PROGRAM.replace(b"0 3 1", b"0 3 2"))
            run = subprocess.run

            def quiet(*args, **kwargs):
                return run(*args, **kwargs, capture_output=True, text=True)

            with (
                patch.object(subprocess, "run", quiet),
                self.assertRaises(subprocess.CalledProcessError) as err,
            ):
                compile_module(out, out, "StaleInput", source)
            self.assertIn("sameReplay original", err.exception.stdout + err.exception.stderr)


if __name__ == "__main__":
    unittest.main()
