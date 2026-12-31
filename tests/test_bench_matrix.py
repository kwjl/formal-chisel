"""Regression checks for the four cold builds and three distinct baselines."""

import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
import bench_matrix as matrix
from sail_boom_refill import import_copy, product_source

import build
import native_system


class ColdMatrixTest(unittest.TestCase):
    @unittest.skipUnless((matrix.ROOT / ".tools/sail/lean/bin/lean").is_file(), "requires Lean 4.29")
    def test_slot_uniqueness_rechecks_routing(self):
        ids = list(range(64))
        identity = native_system._slot_uniqueness(ids, ids)
        reverse = native_system._slot_uniqueness(ids[::-1], ids)
        self.assertIn("List.nodup_range", identity)
        self.assertEqual(reverse, "by decide")
        code = f"""import Std.Tactic.BVDecide
def routed : List Nat := {ids}
theorem wiring : routed = List.range 64 := by decide
def slots : List Nat := {ids}
theorem slots_unique : slots.Nodup := {identity}
namespace Permutation
def slots : List Nat := [2, 0, 1]
theorem slots_unique : slots.Nodup := {reverse}
end Permutation
"""
        run = subprocess.run

        def quiet(*args, **kwargs):
            return run(*args, **kwargs, capture_output=True, text=True)

        with (tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run", quiet),
              patch.dict(os.environ, FC_LEAN_MODULES="1", LEAN="", LEAN_SYSROOT="")):
            build.lean(Path(tmp), "Slots.lean", code, module=True, export=False)
            changed = code.replace(f"slots : List Nat := {ids}", f"slots : List Nat := {ids[:-1] + [0]}")
            with self.assertRaises(subprocess.CalledProcessError):
                build.lean(Path(tmp), "Duplicate.lean", changed, module=True, export=False)

    def test_order(self):
        orders = [matrix.round_order(i) for i in range(4)]
        for position in zip(*orders, strict=True):
            self.assertCountEqual(position, matrix.MODES)
        pairs = [pair for order in orders for pair in itertools.pairwise(order)]
        self.assertCountEqual(pairs, itertools.permutations(matrix.MODES, 2))

    def test_ratios_use_correct_baselines(self):
        def run(cost):
            return {"wall_seconds": cost, "cpu_seconds": 2 * cost, "peak_rss_bytes": 5 * cost}

        rows = {
            "native": [run(2), run(4)],
            "native_lean": [run(5), run(7)],
            "scala": [run(29), run(31)],
            "scala_lean": [run(41), run(43)],
        }
        result = matrix.report(rows)["comparisons"]
        for name, ratio in [("generation", 10), ("verified", 7), ("replacement", 5)]:
            goals = result[name]["goals"]
            for key in ("wall_seconds", "cpu_seconds", "peak_rss_bytes"):
                self.assertEqual(goals[key]["scala_over_native"], ratio)
                self.assertEqual(goals[key]["met"], ratio >= goals[key]["target_factor"])
        rows["scala"].pop()
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            matrix.report(rows)

    def test_generation_guards(self):
        for scala in (False, True):
            with tempfile.TemporaryDirectory() as tmp:
                folder = Path(tmp)
                env = matrix.bench.worker_environment(folder, scala=scala, verify=False)
                names = ["lean", env["LEAN"]] if scala else ["lean", "java", "scalac"]
                for name in names:
                    self.assertEqual(subprocess.run([name], env=env, check=False).returncode, 99)
                self.assertEqual(len((folder / "forbidden").read_text().splitlines()), len(names))

    def test_lean_scheduling(self):
        with tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run") as run:
            for value in ("true", "false"):
                with patch.dict(os.environ, FC_LEAN_ELAB_ASYNC=value):
                    matrix.lean(Path(tmp), "Proof.lean", "import Std", module=True)
                args = run.call_args.args[0]
                self.assertIn("-DElab.async=" + value, args)
                self.assertIn("-DwarningAsError=true", args)
                self.assertIn("-Dcompiler.extract_closed=false", args)
            with patch.dict(os.environ, FC_LEAN_ELAB_ASYNC="invalid"), self.assertRaises(ValueError):
                matrix.lean(Path(tmp), "Proof.lean", "import Std")
            self.assertEqual(run.call_count, 2)

    def test_lean_module_header(self):
        code = "import Data\nimport Std.Tactic.BVDecide\n\ntheorem checked : True := trivial\n"
        with (tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run") as run,
              patch.dict(os.environ, FC_LEAN_MODULES="1", LEAN="lean-for-modules")):
            folder = Path(tmp)
            out = folder / "sail"
            out.mkdir()
            src = folder / "Proof.lean"
            matrix.lean(folder, src.name, code, module=True)
            self.assertEqual(run.call_args.args[0][0], "lean-for-modules")
            self.assertEqual(run.call_args.kwargs["env"]["LEAN_ABORT_ON_PANIC"], "1")
            self.assertIn("-DwarningAsError=true", run.call_args.args[0])
            self.assertEqual(import_copy(src, out).read_text(), code)
            self.assertEqual(src.read_text(), build.module_source(code))
            self.assertTrue(src.read_text().startswith(build.MODULE_HEADER + "public import Data\npublic import Std."))
            self.assertEqual(product_source(out / src.name), code)
            src.write_text(build.module_source(code, compact=False))
            self.assertEqual(product_source(src), code)
            src.write_text(build.module_source(code).replace("import Init.ByCases", "import Init"))
            with self.assertRaisesRegex(ValueError, "unexpected generated"):
                product_source(src)
            src.write_text(build.module_source(code))
            src.write_text(src.read_text().replace("@[expose] ", ""))
            with self.assertRaisesRegex(ValueError, "unexpected generated"):
                product_source(src)
            with self.assertRaisesRegex(ValueError, "import header"):
                matrix.lean(folder, src.name, "theorem t : True := trivial", module=True)
            os.environ["FC_LEAN_MODULES"] = "invalid"
            with self.assertRaisesRegex(ValueError, "FC_LEAN_MODULES"):
                matrix.lean(folder, src.name, code, module=True)
            self.assertEqual(run.call_count, 1)

    def test_sdk_hint_closure_and_binary_only_fallback(self):
        with tempfile.TemporaryDirectory() as tmp:
            sdk = Path(tmp)
            lib = sdk / "lib/lean"
            modules = {"Std.Tactic.BVDecide": "public import Std.Sat.Model\n",
                       "Std.Sat.Model": "public import Std.Tactic.BVDecide\nimport Std.Unrelated\n",
                       "Std.Unrelated": ""}
            for line in build.MODULE_HEADER.splitlines():
                if line.startswith("import "):
                    modules[line.split()[1]] = ""
            for name, text in modules.items():
                file = Path(*name.split("."))
                src = (sdk / "src/lean" / file).with_suffix(".lean")
                src.parent.mkdir(parents=True, exist_ok=True)
                src.write_text(text)
                obj = (lib / file).with_suffix(".olean")
                obj.parent.mkdir(parents=True, exist_ok=True)
                obj.touch()
            hints = json.loads(build._sdk_imports(lib))
            self.assertEqual(set(hints), modules.keys() - {"Std.Unrelated"})
            (sdk / "src/lean/Std/Tactic/BVDecide.lean").unlink()
            self.assertEqual(json.loads(build._sdk_imports.__wrapped__(lib)).keys(), modules.keys())

    @unittest.skipUnless((matrix.ROOT / ".tools/sail/lean/bin/lean").is_file(), "requires Lean 4.29")
    def test_pinned_sdk_public_imports(self):
        # Compare actual exported objects with normal CLI import resolution.
        # A custom SDK root must bypass the pre-resolved path table.
        sdk = matrix.ROOT / ".tools/sail/lean"
        source = ("import Std.Tactic.BVDecide\n"
                  "def flipBits (x : BitVec 8) := ~~~x\n"
                  "theorem twice (x : BitVec 8) : flipBits (flipBits x) = x := by unfold flipBits; bv_decide\n")
        run = subprocess.run
        setups = []

        def inspect(args, **kwargs):
            for arg in args:
                if str(arg).startswith("--setup="):
                    path = Path(arg.split("=", 1)[1])
                    setups.append(path)
                    setup = json.loads(path.read_text())
                    self.assertEqual(setup["name"], "Flip")
                    self.assertNotIn("imports", setup)
                    table = setup["importArts"]
                    self.assertIn("Std.Tactic.BVDecide", table)
                    for key, files in table.items():
                        self.assertTrue(key.startswith(("Init.", "Std.")))
                        self.assertEqual([Path(p).suffix for p in files], [".olean", ".ir"])
            return run(args, **kwargs)

        with (tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run", inspect),
              patch.dict(os.environ, FC_LEAN_MODULES="1", LEAN="", LEAN_SYSROOT="")):
            folder = Path(tmp)
            build.lean(folder, "Flip.lean", source, module=True)
            self.assertEqual(len(setups), 1)
            self.assertFalse(setups[0].exists())
            os.environ["LEAN_SYSROOT"] = str(sdk)
            other = folder / "normal"
            other.mkdir()
            build.lean(other, "Flip.lean", source, module=True)
            self.assertEqual(len(setups), 1)
            for name in ("Flip.olean", "Flip.ir"):
                self.assertEqual((folder / name).read_bytes(), (other / name).read_bytes())

    @unittest.skipUnless((matrix.ROOT / ".tools/sail/lean/bin/lean").is_file(), "requires Lean 4.29")
    def test_module_kernel_rejects_false_consumer(self):
        # The downstream theorem has to unfold a generated definition.
        # One changed input bit must fail even with object export off.
        run = subprocess.run

        def quiet(*args, **kwargs):
            return run(*args, **kwargs, capture_output=True, text=True)

        with (tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run", quiet),
              patch.dict(os.environ, FC_LEAN_MODULES="1", LEAN="", LEAN_SYSROOT="")):
            folder = Path(tmp)
            source = "import Std.Tactic.BVDecide\ndef inc (x : BitVec 4) := x + 1\n"
            proof = "import Adder\nexample (x : BitVec 4) : inc x = x + 1 := by unfold inc; bv_decide\n"
            matrix.lean(folder, "Adder.lean", source, module=True)
            build.release_module_scratch(folder, "Adder.lean")
            self.assertEqual({p.name for p in folder.iterdir()}, {"Adder.lean", "Adder.olean"})
            matrix.lean(folder, "Good.lean", proof, module=True, export=False)
            with self.assertRaises(subprocess.CalledProcessError) as caught:
                matrix.lean(folder, "Bad.lean", proof.replace("inc x", "inc (x ||| 1)"), module=True, export=False)
            self.assertIn("counterexample", caught.exception.stdout + caught.exception.stderr)

    def test_keep_custom_compiler_artifacts(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            parts = {folder / ("Check." + s) for s in ("ir", "olean", "olean.server", "olean.private")}
            for part in parts:
                part.touch()
            for modules, compiler, root in [("0", "", ""), ("1", "custom", ""), ("1", "", "/custom")]:
                with patch.dict(os.environ, FC_LEAN_MODULES=modules, LEAN=compiler, LEAN_SYSROOT=root):
                    build.release_module_scratch(folder, "Check.lean")
                    self.assertEqual(set(folder.iterdir()), parts)

    def test_leaf_checked_without_object(self):
        with tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run") as run:
            matrix.lean(Path(tmp), "Leaf.lean", "import Std", module=True, export=False)
            args = run.call_args.args[0]
            self.assertNotIn("-o", args)
            self.assertIn("-DwarningAsError=true", args)
            self.assertEqual(args[-1], Path(tmp) / "Leaf.lean")
            self.assertTrue(run.call_args.kwargs["check"])

    def test_parallel_proof_schedule(self):
        with (tempfile.TemporaryDirectory() as tmp, patch("build.subprocess.run") as run,
              patch.dict(os.environ, FC_LEAN_JOBS="8", FC_LEAN_MODULES="0")):
            os.environ.pop("FC_LEAN_ELAB_ASYNC", None)
            for name, flag in (("Reply", "true"), ("LoadMiss", "false")):
                matrix.lean(Path(tmp), name + ".lean", "import Std", module=True)
                args = run.call_args.args[0]
                self.assertIn("-DElab.async=" + flag, args)
                self.assertIn("-DwarningAsError=true", args)
            os.environ["FC_LEAN_MODULES"] = "1"
            os.environ["LEAN"] = "module-compiler"
            matrix.lean(Path(tmp), "Reply.lean", "import Std", module=True)
            args = run.call_args.args[0]
            for flag in ("-DgenSizeOf=false", "-DgenSizeOfSpec=false", "-DElab.async=false"):
                self.assertIn(flag, args)
            os.environ["FC_LEAN_JOBS"] = "1"
            matrix.lean(Path(tmp), "LoadMiss.lean", "import Std", module=True)
            self.assertFalse(any(str(arg).startswith("-DElab.async=") for arg in run.call_args.args[0]))

    def test_generation_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            out = folder / "result"
            out.mkdir()
            info = {"core": "boom", "harts": 64, "top": "NativeSystem",
                    "rtl": ["BoomTile.sv"], "lean": [], "sha256": {}}
            for name in matrix.bench.hardware_files(info):
                data = b"BoomTile.sv\n" if name == "filelist.f" else name.encode()
                info["sha256"][name] = hashlib.sha256(data).hexdigest()
                (out / name).write_bytes(data)
            (out / "manifest.json").write_text(json.dumps(info))
            hashes, proofs = matrix.inspect(folder, "scala")
            self.assertEqual(list(hashes), ["hardware"])
            self.assertEqual(proofs, [])
            with self.assertRaisesRegex(RuntimeError, "Incomplete Lean"):
                matrix.inspect(folder, "scala_lean")
            extra = out / "Leftover.lean"
            extra.touch()
            with self.assertRaisesRegex(RuntimeError, "Unexpected Lean"):
                matrix.inspect(folder, "scala")
            extra.unlink()
            (out / "BoomTile.sv").write_bytes(b"changed")
            with self.assertRaisesRegex(RuntimeError, "Manifest"):
                matrix.inspect(folder, "scala")

    def test_mismatch_stops_report(self):
        def changed(out, mode):
            return {}, {"hardware": mode}, [], {}

        with tempfile.TemporaryDirectory() as tmp, patch.object(matrix, "sample", changed):
            report = Path(tmp) / "report.json"
            with self.assertRaisesRegex(RuntimeError, "Mismatched hardware"):
                matrix.compare(1, report)
            self.assertFalse(report.exists())


if __name__ == "__main__":
    unittest.main()
