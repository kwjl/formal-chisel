"""Regression checks for public Lean exports in the measured reset product."""

from contextlib import chdir, redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
import build
import native_system as system

SDK = build.ROOT / ".tools/sail/lean/bin"


class ProductCheckerTest(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, FC_LEAN_MODULES="1", FC_LEAN_JOBS="2",
                         FC_LEAN_ELAB_ASYNC="auto", LEAN_NUM_THREADS="1", LEAN="", LEAN_SYSROOT="")
        env.start()
        self.addCleanup(env.stop)

    def test_checker_import_parts_preserve_private_dependencies(self):
        with tempfile.TemporaryDirectory() as tmp:
            sdk = Path(tmp) / "sdk"
            src, lib = sdk / "src/lean/Lean", sdk / "lib/lean/Lean"
            src.mkdir(parents=True)
            lib.mkdir(parents=True)
            for name in ("Private", "Transitive", "Public"):
                (lib / (name + ".olean")).touch()
                (lib / (name + ".olean.private")).touch()
            (src / "Private.lean").write_text("public import all Lean.Transitive\n")
            source = "import all Lean.Private\nimport Lean.Public\n"
            # An incomplete or binary-only SDK must use Lean's own resolver.
            self.assertEqual(build._checker_setup(sdk, source, Path(tmp)), [])
            (src / "Transitive.lean").write_text("import all Lean.Private\n")
            setup = Path(tmp) / "compiler.json"
            self.assertEqual(build._checker_setup(sdk, source, Path(tmp)), ["--setup=" + str(setup)])
            self.assertEqual(json.loads(setup.read_text())["importArts"], {
                "Lean.Public": [str(lib / "Public.olean"), str(lib / "Public.ir")]})

    @unittest.skipUnless(all(os.access(SDK / name, os.X_OK) for name in ("lean", "leanc")),
                         "requires the Lean 4.29 SDK")
    def test_native_lrat_encoding(self):
        # Compare the exact text expected by Lean's reflection verifier and
        # exercise both fallback cases independently of solver heuristics.
        source = """import Std.Tactic.BVDecide.LRAT.Parser
open Std.Tactic.BVDecide.LRAT
@[extern "fc_lrat"]
opaque encode (proof : @& Array IntAction) : Option String
def main : IO UInt32 := do
  let actions : Array IntAction := #[
    .addRup 42 #[1,-20,300,-4000] #[9,10], .del #[1,2,3], .addEmpty 43 #[12,42]]
  unless encode actions == some (lratProofToString actions) do return 1
  unless encode #[] == some "" do return 2
  unless (encode #[.addRat 6 #[1] (1,true) #[] #[]]).isNone do return 3
  unless (encode #[.del #[1, 2^100]]).isNone do return 4
  unless (encode #[.addRup 3 #[-(2^100)] #[]]).isNone do return 5
  return 0
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = dict(os.environ, LEAN_SYSROOT=str(SDK.parent), LEAN_PATH=tmp)
            (root / "Test.lean").write_text(source)
            subprocess.run([SDK / "lean", "-c", "Test.c", "Test.lean"], cwd=root, env=env, check=True)
            subprocess.run([SDK / "leanc", "-O2", "-leanshared", "-Xlinker", "-rpath",
                            "-Xlinker", SDK.parent / "lib/lean", "-o", "test", "Test.c",
                            build.ROOT / "formal/ProductLRAT.c"], cwd=root, env=env, check=True)
            subprocess.run([root / "test"], cwd=root, env=env, check=True)

    @unittest.skipUnless(all(os.access(SDK / name, os.X_OK) for name in ("lean", "leanc", "cadical")),
                         "requires the Lean 4.29 SDK")
    def test_public_exports_and_rejection(self):
        model = """import Std.Tactic.BVDecide
structure Register where
  data : BitVec 8
def invertByte (x : BitVec 8) := ~~~x
private theorem hidden (x : BitVec 8) : invertByte x = ~~~x := rfl
theorem spec (x : BitVec 8) : invertByte x = ~~~x := hidden x
"""
        proof = """import Model
theorem twice (x : BitVec 8) : invertByte (invertByte x) = x := by
  rw [spec, spec]
  bv_decide
"""
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            # Keep both paths relative and outside the repository. The linker,
            # SDK and driver each resolve paths from different working directories.
            stock, product = Path("stock"), Path("product proofs")
            stock.mkdir()
            product.mkdir()
            check = build.product_checker(product)
            self.assertIsNot(check, build.lean)
            if (sys.platform == "darwin" and (SDK.parent / "lib/lean/libleanshared.dylib").is_file()
                    and os.access("/usr/bin/otool", os.X_OK)):
                linked = subprocess.check_output(
                    ["/usr/bin/otool", "-L", product / "checker/check"], text=True)
                self.assertIn("libleanshared.dylib", linked)
                self.assertNotIn("libLake_shared.dylib", linked)
            for name, source in (("Model", model), ("Consumer", proof)):
                filename = name + ".lean"
                code = system._proof_definitions(filename, source)
                build.lean(stock, filename, code, module=True)
                check(product, filename, code, module=True)
                for suffix in (".lean", ".olean"):
                    self.assertEqual((stock / (name + suffix)).read_bytes(),
                                     (product / (name + suffix)).read_bytes())
                for suffix in (".olean.private", ".olean.server", ".ir"):
                    self.assertFalse((product / (name + suffix)).exists())
                build.release_module_scratch(stock, filename)

            # A terminal consumer still undergoes full checking.
            terminal = """import Consumer
theorem endProof (r : Register) : invertByte (invertByte r.data) = r.data := twice r.data
"""
            check(product, "End.lean", terminal, module=True, export=False)
            self.assertFalse((product / "End.olean").exists())
            # Exercise a real SAT query, including fallback for a non-default mode.
            sat = """import Model
theorem arithmetic (a b : BitVec 8) : a + b - a = b := by bv_decide
"""
            build.lean(stock, "Solver.lean", sat, module=True)
            check(product, "Solver.lean", sat, module=True)
            self.assertEqual((stock / "Solver.olean").read_bytes(), (product / "Solver.olean").read_bytes())
            check(product, "TextProof.lean", sat.replace("bv_decide", "bv_decide -binaryProofs"),
                  module=True, export=False)
            # A solver that claims UNSAT but supplies garbage must never
            # authorize an invalid theorem, even in a terminal module.
            solver = Path(tmp) / "bad solver"
            solver.write_text('#!/bin/sh\necho "s UNSATISFIABLE"\necho garbage > "$2"\nexit 20\n')
            solver.chmod(0o755)
            invalid = sat.replace("import Model", f'import Model\nset_option sat.solver "{solver}"')
            invalid = invalid.replace("= b :=", "= 0 :=")
            incomplete = Path(tmp) / "incomplete proof"
            incomplete.write_text('#!/bin/sh\necho "s UNSATISFIABLE"\necho "1 d 1 0" > "$2"\nexit 20\n')
            incomplete.chmod(0o755)
            # A deletion parses, but cannot certify this false goal.
            uncertified = invalid.replace(str(solver), str(incomplete)).replace("bv_decide", "bv_decide -trimProofs")
            for name, bad, reason in (
                ("FalseGoal", proof.replace("= x :=", "= 0 :="), "counterexample"),
                ("Unfinished", "import Model\ntheorem unfinished : True := by sorry\n", "sorry"),
                ("MissingDep", "import Absent\ntheorem valid : True := trivial\n", "Absent"),
                ("Broken", terminal + "theorem broken : True := (\n", "unexpected"),
                ("Warning", terminal + "def unused (x : Nat) := 1\n", "unused variable"),
                ("BadCertificate", invalid, "invalid LRAT"),
                ("IncompleteCertificate", uncertified, "certificate could not be verified"),
            ):
                with self.subTest(name=name), redirect_stderr(StringIO()):
                    with self.assertRaises(subprocess.CalledProcessError) as rejected:
                        check(product, name + ".lean", bad, module=True, export=name != "BadCertificate")
                    self.assertIn(reason, rejected.exception.stdout + rejected.exception.stderr)
                    self.assertFalse((product / (name + ".olean")).exists())

    @unittest.skipUnless(all(os.access(SDK / name, os.X_OK) for name in ("lean", "leanc", "cadical")),
                         "requires the Lean 4.29 SDK")
    def test_worker_isolation_and_release(self):
        leaf = "import Std.Tactic.BVDecide\ndef marker : Nat := 17\n"
        other = "import Std.Tactic.BVDecide\ndef marker : Nat := 42\n"
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            check = build.product_checker(folder)
            driver = check.keywords["_public_driver"]
            driver.idle_seconds = 2
            driver.batch_size = 3
            with patch("build.subprocess.Popen", wraps=subprocess.Popen) as spawn:
                # Both declarations must succeed in one worker. Importing
                # only the first module must give that definition alone.
                check(folder, "First.lean", leaf, module=True)
                check(folder, "Second.lean", other, module=True)
                check(folder, "Third.lean", "import First\ntheorem isolated : marker = 17 := rfl\n",
                      module=True)
                self.assertEqual(spawn.call_count, 1)
                self.assertFalse(driver.idle)
                # A failure in the second check cannot be confused with a
                # previous success or informational output from the source.
                check(folder, "Fourth.lean", leaf, module=True)
                with redirect_stderr(StringIO()), self.assertRaises(subprocess.CalledProcessError) as err:
                    check(folder, "Bad.lean", 'import Std.Tactic.BVDecide\n#eval "OK"\n#check marker\n',
                          module=True)
                self.assertIn("marker", err.exception.stdout)
                self.assertEqual(spawn.call_count, 2)
                self.assertFalse(driver.idle)
                self.assertFalse((folder / "Bad.olean").exists())
                driver.idle_seconds = 0.1
                check(folder, "Last.lean", leaf, module=True)
                self.assertEqual(spawn.call_count, 3)
                with driver.lock:
                    timers = [timer for _, _, timer in driver.idle.values()]
                for timer in timers:
                    timer.join(3)
                    self.assertFalse(timer.is_alive())
                self.assertFalse(driver.idle)
                # A generated dependency need not export BVDecide. Checking
                # the actual imports must discard the cached SDK prefix in
                # that case, even after a root used it in the same worker.
                driver.idle_seconds = 2
                with redirect_stdout(StringIO()) as warm:
                    check(folder, "Warm.lean", leaf + "#check Std.Sat.AIG\n", module=True)
                self.assertIn("Std.Sat.AIG", warm.getvalue())
                check(folder, "Minimal.lean", "import Init.ByCases\ndef minimal : Nat := 4\n",
                      module=True)
                with redirect_stderr(StringIO()), self.assertRaises(subprocess.CalledProcessError) as err:
                    check(folder, "NoBV.lean", "import Minimal\n#check minimal\n#check Std.Sat.AIG\n",
                          module=True)
                self.assertIn("Std.Sat.AIG", err.exception.stdout)
                self.assertEqual(spawn.call_count, 4)
                self.assertFalse((folder / "NoBV.olean").exists())
                self.assertFalse(driver.idle)

    def test_cli_fallbacks(self):
        with (tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run") as run,
              patch.object(build, "ROOT", Path(tmp))):
            out = Path(tmp)
            sdk = out / ".tools/sail/lean/bin"
            sdk.mkdir(parents=True)
            for tool in ("lean", "leanc"):
                (sdk / tool).touch(mode=0o755)
            for env in ({"FC_LEAN_MODULES": "0"}, {"FC_LEAN_JOBS": "1"}, {"LEAN": "custom"},
                        {"LEAN_SYSROOT": tmp}, {"FC_LEAN_ELAB_ASYNC": "true"},
                        {"FC_LEAN_ELAB_ASYNC": "false"}):
                with self.subTest(env=env), patch.dict(os.environ, env):
                    self.assertIs(build.product_checker(out), build.lean)
            # A binary-only Lean installation might omit leanc.
            (sdk / "leanc").chmod(0o644)
            self.assertIs(build.product_checker(out), build.lean)
            (sdk / "leanc").unlink()
            self.assertIs(build.product_checker(out), build.lean)
            run.assert_not_called()

    def test_scheduler_scope_and_compiler_failure(self):
        inputs = {"fabric.json": b'{"tiles":["boom"]}'}
        cases = {"Memory.lean": "import Std\n"}

        def stock(out, name, code, **kwargs):
            (out / name).write_text(code)

        with (patch.object(system, "FABRIC_PROOFS", set(cases)),
              patch("fabric_proof.certificates", return_value=cases),
              patch("build.lean", stock), patch("build.product_checker") as compile_checker):
            system._prove_fabric(inputs, stock)
            system._prove_fabric(inputs, lambda *a, **kw: stock(*a, **kw), reset=object())
            with patch.dict(os.environ, FC_LEAN_MODULES="0"):
                system._prove_fabric(inputs, stock, reset=object())
            compile_checker.assert_not_called()
            compile_checker.side_effect = subprocess.CalledProcessError(1, ["leanc"])
            with self.assertRaises(subprocess.CalledProcessError):
                system._prove_fabric(inputs, stock, reset=object())

    def test_compilation_shares_worker_limit_and_hands_off(self):
        # Two independent proofs, followed by a common consumer. With two
        # workers, the checker build occupies one slot. Hold the first proof
        # until the other slot has switched to the compiled checker.
        cases = {"Memory.lean": "import Std\n", "Ports.lean": "import Std\n",
                 "Slot.lean": "import Memory\nimport Ports\n"}
        first, ready = Event(), Event()
        calls = []

        def stock(out, name, code, *, module, export):
            self.assertEqual(name, "Memory.lean")
            calls.append(("stock", name, export))
            first.set()
            self.assertTrue(ready.wait(5), "checker compilation blocked early proofs")
            (out / name).write_text(code)

        def checked(out, name, code, *, module, export):
            calls.append(("driver", name, export))
            ready.set()
            (out / name).write_text(code)

        def compile_checker(out):
            self.assertTrue(first.wait(5), "proof work did not overlap driver compilation")
            return checked

        with (patch.object(system, "FABRIC_PROOFS", set(cases)),
              patch("fabric_proof.certificates", return_value=cases),
              patch("build.lean", stock), patch("build.product_checker", compile_checker),
              patch("os.cpu_count", return_value=2)):
            result = system._prove_fabric({"fabric.json": b'{"tiles":["boom"]}'}, stock, reset=object())
        self.assertEqual(set(result), set(cases))
        self.assertEqual(calls, [("stock", "Memory.lean", True), ("driver", "Ports.lean", True),
                                 ("driver", "Slot.lean", False)])


if __name__ == "__main__":
    unittest.main()
