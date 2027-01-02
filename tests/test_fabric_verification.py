"""Exercise build/verification scheduling without elaborating a CPU."""

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from threading import Event
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
import native_system as system
from generator import Backend


class VerificationTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.out = Path(folder.name)
        self.started = Event()
        self.checked = []
        self.caches = []

        def certificates(src):
            self.checked.append((src / "NativeFabric.sv").read_bytes())
            self.started.set()
            return {name: name for name in system.FABRIC_PROOFS}

        def cache_certificates(src, *, extracted, shared_only=False):
            self.assertFalse(shared_only)
            self.caches.append((src / "NativePlatform.sv").read_bytes())
            extracted("Permission.lean", "Permission.lean")
            return {name: name for name in system.cache_proofs(["rocket", "boom"])}

        def build(out, *args, **kwargs):
            self.assertTrue(
                self.started.wait(5), "fabric checks did not overlap elaboration"
            )
            inputs = system._fabric_inputs(system.HERE, ["rocket", "boom"], 8, {})
            inputs["NativePlatform.sv"] = b"shared cache"
            inputs["NativeSystem.sv"] = b"system"
            inputs["NativeDevices.sv"] = b"devices"
            inputs["BoomTile.sv"] = b"tile"
            inputs["RocketTile.sv"] = b"rocket"
            for name, data in inputs.items():
                (out / name).write_bytes(data)
            files = [name for name in inputs if name.endswith(".sv")]
            (out / "filelist.f").write_text("\n".join(files) + "\n")
            return "NativeSystem"

        for target in (
            patch("fabric_proof.certificates", certificates, create=True),
            patch("fabric_proof.cache_certificates", cache_certificates, create=True),
            patch.object(system, "certificate", return_value="platform"),
            patch.object(system, "build", build),
            patch.object(system, "check_rtl"),
        ):
            target.start()
            self.addCleanup(target.stop)

    @staticmethod
    def lean(out, name, code, *, module=False, export=True):
        (out / name).write_text(code)

    def test_export_only_imported_modules(self):
        # Every leaf is checked. Omit the object only when nothing imports it.
        cases = {name: "import Std" for name in system.FABRIC_PROOFS}
        cases["Network.lean"] = "import Slot\nimport Directory\n"
        cases["AXILive.lean"] = "import Memory\n"
        cases["GrantOrder.lean"] = "import Network\n"
        seen = {}

        def check(out, name, code, *, module=False, export=True):
            self.assertTrue(module)
            seen[name] = export
            self.lean(out, name, code, module=module)

        inputs = system._fabric_inputs(system.HERE, ["boom"], 8, {})
        with patch("fabric_proof.certificates", return_value=cases):
            result = system._prove_fabric(inputs, check)
        self.assertEqual(seen.keys(), cases.keys())
        self.assertEqual({name for name, keep in seen.items() if keep},
                         {"Slot.lean", "Directory.lean", "Memory.lean", "Network.lean"})
        self.assertEqual(result, {name: code.encode() for name, code in cases.items()})

    def test_ready_work_on_critical_path_precedes_leaf(self):
        # Monitor was previously left until all earlier leaf proofs finished.
        # An import that is still absent must override the scheduling hint.
        cases = {name: "import Std" for name in system.FABRIC_PROOFS}
        cases["Composition.lean"] = "import Monitor"
        cases["GrantOrder.lean"] = "import Composition"
        cases["Memory.lean"] = "import GrantOrder"
        calls = []

        def check(out, name, code, **kwargs):
            calls.append(name)
            self.lean(out, name, code, **kwargs)

        inputs = system._fabric_inputs(system.HERE, ["boom"], 8, {})
        with patch("fabric_proof.certificates", return_value=cases), patch.dict(
            system.os.environ, FC_LEAN_JOBS="1"
        ):
            system._prove_fabric(inputs, check)
        self.assertEqual(sorted(calls), sorted(cases))
        chain = ["Monitor.lean", "Composition.lean", "GrantOrder.lean", "Memory.lean", "MemoryRTL.lean"]
        self.assertEqual([name for name in calls if name in chain], chain)

    def test_fresh_checks(self):
        system.verified_build(self.out, "mixed", 2, {}, self.lean)
        self.assertEqual(
            {p.name for p in self.out.glob("*.lean")},
            system.FABRIC_PROOFS | system.cache_proofs(["rocket", "boom"]) | {"Platform.lean"},
        )
        self.assertEqual(len(self.checked), 1)
        self.assertEqual(self.caches, [b"shared cache"])
        (self.out / "NativeFabric.sv").write_bytes(b"modified")
        (self.out / "NativePlatform.sv").write_bytes(b"new cache")
        system.verify(self.out, "mixed", 2, self.lean)
        self.assertEqual(self.checked[1:], [b"modified"])
        self.assertEqual(self.caches[1:], [b"new cache"])

    @unittest.skipUnless((system.ROOT / ".tools/sail/lean/bin/lean").is_file(), "requires Lean 4.29")
    def test_three_hart_ingress_on_both_sdks(self):
        # Three harts exercise non-power-of-two masks. Lean 4.19 used to
        # accept simplification here during elaboration and fail in the kernel.
        import build
        import fabric_proof

        inputs = system._fabric_inputs(system.HERE, ["rocket", "rocket", "boom"], 8, {})
        for name, data in inputs.items():
            (self.out / name).write_bytes(data)
        for mode in ("0", "1"):
            with self.subTest(modules=mode), patch.dict(
                system.os.environ, FC_LEAN_MODULES=mode, LEAN="", LEAN_SYSROOT=""
            ):
                source = fabric_proof.ingress_obligation(self.out)
                self.assertNotIn("@reset_reduction@", source)
                build.lean(self.out, "Ingress.lean", source, module=True, export=False)

    def test_logical_models_preserve_cross_module_proofs(self):
        import build
        model = """import Std.Tactic.BVDecide
private def keep (x : BitVec 8) := x
def invertByte (x : BitVec 8) := ~~~x
theorem spec (x : BitVec 8) : invertByte x = ~~~x := rfl
"""
        proof = """import Model
theorem twice (x : BitVec 8) : invertByte (invertByte x) = x := by
  rw [spec, spec]
  bv_decide
"""
        code = system._proof_definitions("Model.lean", model)
        self.assertIn("private noncomputable def keep", code)
        self.assertIn("set_option genInjectivity false", code)
        self.assertNotIn("genInjectivity", system._proof_definitions("Load.lean", model))
        check = system._proof_definitions("Consumer.lean", proof)
        run = subprocess.run

        def quiet(*args, **kwargs):
            return run(*args, **kwargs, capture_output=True, text=True)

        with patch.dict(system.os.environ, FC_LEAN_MODULES="1", LEAN="", LEAN_SYSROOT=""):
            build.lean(self.out, "Model.lean", code, module=True)
            build.release_module_scratch(self.out, "Model.lean")
            build.lean(self.out, "Consumer.lean", check, module=True, export=False)
            bad = check.replace("= x :=", "= 0 :=")
            with patch("build.subprocess.run", quiet), self.assertRaises(subprocess.CalledProcessError) as rejected:
                build.lean(self.out, "Changed.lean", bad, module=True, export=False)
            self.assertIn("counterexample", rejected.exception.stdout + rejected.exception.stderr)

    def test_reset_scope(self):
        for profile, mode in (("hw-only", None), ("hw-only", "typo"), ("hw-synth", "deterministic"),
                              ("fast", "deterministic")):
            backend = Backend(self.out, profile)
            self.assertIsNone(backend.reset)
            with self.assertRaisesRegex(ValueError, "system.reset"):
                backend.select_reset(mode)
        backend = Backend(self.out, "hw-only")
        backend.select_reset("deterministic")
        for core, count in (("boom", 1), ("mixed", 64), ("rocket", 64)):
            with self.assertRaisesRegex(ValueError, "64 homogeneous Large BOOM"):
                system.verified_build(self.out, core, count, {}, self.lean,
                                      scala_tile=True, scala_backend=backend)

    def test_reset_replay(self):
        def transform(src):
            return src | {"B.sv": b"reset"}

        (self.out / "A.sv").write_bytes(b"first")
        (self.out / "B.sv").write_bytes(b"normal")
        files = self.out / "filelist.f"
        files.write_text("B.sv\nA.sv\n")
        with (patch.object(system.BoomReset, "SOURCE", hashlib.sha256(b"first\nnormal").hexdigest()),
              patch.object(system.BoomReset, "LINKED", hashlib.sha256(b"first\nreset").hexdigest()),
              patch("boom_reset.transform_split", transform)):
            with self.assertRaisesRegex(ValueError, "unexpected normal"):
                system.BoomReset().apply(self.out)
            files.write_text("./A.sv\n./B.sv\n")
            linked = self.out / "linked.sv"
            direct = system.BoomReset()
            direct.apply(self.out, linked)
            self.assertEqual((self.out / "B.sv").read_bytes(), b"normal")
            self.assertEqual(linked.read_bytes(), b"first\nreset")
            direct.validate(linked.read_bytes())
            self.assertEqual(direct.audit(), direct.expected())
            reset = system.BoomReset()
            reset.apply(self.out)
            snapshot = self.out / "normal.sv"
            reset.write_normal(snapshot)
            self.assertEqual(snapshot.read_bytes(), b"first\nnormal")
            with self.assertRaisesRegex(ValueError, "unchecked"):
                reset.audit()
            with self.assertRaisesRegex(ValueError, "unexpected linked"):
                reset.validate(b"first\naltered")
            reset.validate(b"first\nreset")
            self.assertEqual(reset.audit(), reset.expected())
            for replay in (reset.files, {"A.sv": b"first"}, {"A.sv": b"first\nreset!"}):
                with patch("boom_reset.transform_split", return_value=replay), \
                        self.assertRaisesRegex(ValueError, "differs"):
                    reset.validate(b"first\nreset")
            with self.assertRaisesRegex(ValueError, "unchecked"):
                reset.audit()

    def test_bundled_tile_header(self):
        from wiring_proof import module_header

        file = self.out / "Tile.sv"
        other = "// CIRCT\nmodule Tile2();\nendmodule\nmodule A #(parameter N=1)();\nendmodule\n"
        header = "module Tile(\n  input clock\n);"
        file.write_text(other + header + "\nendmodule\n")
        self.assertEqual(module_header(file, "Tile"), header)
        file.write_bytes((other + header.replace("(\n", "(// ;\n")).replace("\n", "\r\n").encode())
        self.assertEqual(module_header(file, "Tile"), header)
        for contents in (other, other + header[:-1], other + header[:-1] + "\nmodule Next();",
                         other + header + "\n" + header, other + header + "\nmodule  Tile();"):
            file.write_text(contents)
            with self.subTest(contents=contents), self.assertRaisesRegex(ValueError, "Unsupported RTL wiring"):
                module_header(file, "Tile")

    def test_reset_proof_inputs(self):
        reset = system.BoomReset()
        reset.files = {"BoomTile.sv": b"normal"}
        reset.SOURCE = hashlib.sha256(b"normal").hexdigest()
        inputs = system._fabric_inputs(system.HERE, ["boom"] * 64, 8, {})
        linked = system.Future()
        linked.set_result({"BoomTile.sv": b"reset"})

        def cache(src, *, extracted, shared_only, private_tile):
            self.assertFalse(shared_only)
            self.assertEqual((src / "BoomTile.sv").read_bytes(), b"reset")
            self.assertEqual((private_tile / "BoomTile.sv").read_bytes(), b"normal")
            if mutate:
                (private_tile / "BoomTile.sv").write_bytes(b"changed")
            proofs = {name: name for name in system.cache_proofs(["boom"])}
            proofs["Cache.lean"] = "import Std\ndef enabled := true\n"
            extracted("Cache.lean", proofs["Cache.lean"])
            return proofs

        with patch("fabric_proof.cache_certificates", cache), patch.dict(system.os.environ, FC_LEAN_MODULES="1"):
            mutate = False
            proofs = system._prove_fabric(inputs, self.lean, linked, reset=reset)
            self.assertEqual(set(proofs), system.FABRIC_PROOFS | system.cache_proofs(["boom"]))
            self.assertIn(b"noncomputable def enabled", proofs["Cache.lean"])
            mutate = True
            with self.assertRaisesRegex(ValueError, "private BOOM tile changed"):
                system._prove_fabric(inputs, self.lean, linked, reset=reset)

    def test_reset_releases_only_normal_source_before_linked_import(self):
        from types import SimpleNamespace

        self.started.set()
        system.build(self.out)
        reset = system.BoomReset()
        reset.files = {"tile": b"normal"}
        reset.LINKED = hashlib.sha256(b"tile").hexdigest()
        with self.assertRaisesRegex(ValueError, "unchecked"):
            reset.release_normal()
        pending = SimpleNamespace(reset=reset, cache=system.Future(), checked=system.Future(),
                                  translated=Event(), linked=system.Future(), inputs=system._linked_fabric(self.out))
        pending.cache.set_result(system._cache_inputs(self.out))
        pending.checked.set_result({})
        pending.translated.set()

        def mutate(out, _):
            self.assertIsNone(reset.files)
            self.assertEqual(reset.audit(), reset.expected())
            self.assertEqual(pending.cache.result()["BoomTile.sv"], b"tile")
            (out / "BoomTile.sv").write_bytes(b"changed")

        with (patch("boom_reset.transform_split", return_value={"tile": b"tile"}),
              patch("soc_reset.render", side_effect=lambda x: x),
              patch.object(system, "check_rtl", mutate),
              self.assertRaisesRegex(ValueError, "proof inputs")):
            system.verify(self.out, "mixed", 2, self.lean, _pending=pending)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            reset.apply(self.out)
        with self.assertRaisesRegex(ValueError, "missing private"):
            reset.write_normal(self.out / "retired.sv")

    def test_changed_while_checking(self):
        for name, data in (
            ("NativeMemory.sv", "modified"),
            ("NativePlatform.sv", "modified"),
            ("NativeSystem.sv", "modified"),
            ("NativeDevices.sv", "modified"),
            ("BoomTile.sv", "modified"),
            ("RocketTile.sv", "modified"),
            (
                "fabric.json",
                json.dumps({"tiles": ["boom", "rocket"], "transactions": 8}),
            ),
            (
                "fabric.json",
                json.dumps({"tiles": ["rocket", "boom"], "transactions": 4}),
            ),
            ("filelist.f", "NativeFabric.sv\n"),
        ):

            def mutate(out, top, name=name, data=data):
                (out / name).write_text(data)

            with self.subTest(name=name), patch.object(system, "check_rtl", mutate):
                self.started.clear()
                with self.assertRaisesRegex(ValueError, "proof inputs"):
                    system.verified_build(self.out, "mixed", 2, {}, self.lean)
                self.assertFalse((self.out / "Atomic.lean").exists())

    def test_missing_obligation(self):
        system.verified_build(self.out, "mixed", 2, {}, self.lean)
        with (
            patch("fabric_proof.certificates", return_value={}),
            self.assertRaisesRegex(ValueError, "Missing fabric proof"),
        ):
            system.verify(self.out, "mixed", 2, self.lean)

    def test_linked_cache_required_once(self):
        system.verified_build(self.out, "mixed", 2, {}, self.lean)
        filelist = self.out / "filelist.f"
        linked = filelist.read_text()
        for count in (0, 2):
            with self.subTest(count=count):
                line = "NativePlatform.sv\n"
                filelist.write_text(linked.replace(line, line * count))
                with self.assertRaisesRegex(ValueError, "Cache proof inputs"):
                    system.verify(self.out, "mixed", 2, self.lean)

    def test_missing_cache_obligation(self):
        with (
            patch("fabric_proof.cache_certificates", return_value={}),
            self.assertRaisesRegex(ValueError, "Missing cache proof"),
        ):
            system.verified_build(self.out, "mixed", 2, {}, self.lean)
        self.assertFalse((self.out / "Coherence.lean").exists())

    def test_boom_load_graph_required(self):
        required = {
            "RVFI.lean",
            "BufferGraph.lean",
            "ReplyManager.lean",
            "Match.lean",
            "TagLoad.lean",
            "Latest.lean",
            "CoreLoad.lean",
            "LoadGrant.lean",
        }
        self.assertTrue(required.isdisjoint(system.cache_proofs(["rocket"])))
        required |= {"RocketALU.lean", "BoomALU.lean"}
        proofs = {name: name for name in system.cache_proofs(["rocket", "boom"])}
        for missing in sorted(required):
            with self.subTest(missing=missing):
                incomplete = proofs.copy()
                del incomplete[missing]
                with (
                    patch("fabric_proof.cache_certificates", return_value=incomplete),
                    self.assertRaisesRegex(ValueError, "Missing cache proof"),
                ):
                    system.verified_build(self.out, "mixed", 2, {}, self.lean)
                self.assertFalse((self.out / "Global.lean").exists())

    def test_overlap_from_same_snapshot(self):
        started = Event()
        calls = []

        def check(out, name, code, *, module=False, export=True):
            if name == "Permission.lean":
                calls.append(code)
                started.set()
            self.lean(out, name, code)

        def cache(src, *, extracted, shared_only=False):
            self.assertFalse(shared_only)
            extracted("Permission.lean", "Permission.lean")
            self.assertTrue(started.wait(5), "Lean waited for unrelated extractors")
            return {k: k for k in system.cache_proofs(["rocket", "boom"])}

        with patch("fabric_proof.cache_certificates", cache):
            system.verified_build(self.out, "mixed", 2, {}, check)
        self.assertEqual(calls, ["Permission.lean"])

        def changed(src, *, extracted, shared_only=False):
            return cache(src, extracted=extracted, shared_only=shared_only) | {"Permission.lean": "replaced"}

        with (
            patch("fabric_proof.cache_certificates", changed),
            self.assertRaisesRegex(ValueError, "Changed cache proof"),
        ):
            system.verified_build(self.out, "mixed", 2, {}, check)

    def test_linked_import_waits_for_cache_but_overlaps_lean(self):
        released, linked = Event(), Event()

        def cache(src, *, extracted, shared_only=False):
            self.assertFalse(shared_only)
            self.assertFalse(linked.is_set())
            released.set()
            return {name: name for name in system.cache_proofs(["rocket", "boom"])}

        def link(out, top):
            self.assertTrue(released.is_set())
            linked.set()

        def check(out, name, code, *, module=False, export=True):
            if name == "LoadGrant.lean":
                self.assertTrue(linked.wait(5), "linked import waited for all proofs")
            self.lean(out, name, code)

        with patch("fabric_proof.cache_certificates", cache), patch.object(system, "check_rtl", link):
            system.verified_build(self.out, "mixed", 2, {}, check)
        self.assertTrue(linked.is_set())

    def test_all_proofs_can_finish_while_linker_busy(self):
        # A scheduler slot limit is advisory. In particular, the last proof
        # must remain runnable even if the linked import takes longer.
        finished = Event()
        expected = system.FABRIC_PROOFS | system.cache_proofs(["rocket", "boom"])
        seen = []

        def check(out, name, code, **kwargs):
            self.lean(out, name, code, **kwargs)
            if name != "Platform.lean":
                seen.append(name)
                if len(seen) == len(expected):
                    finished.set()

        def link(out, top):
            self.assertTrue(finished.wait(5), "Lean worker waited for linked import")
            raise ValueError("invalid linked RTL")

        with patch.object(system, "check_rtl", link), patch.dict(
            system.os.environ, FC_LEAN_JOBS="1"
        ), self.assertRaisesRegex(ValueError, "invalid linked RTL"):
            system.verified_build(self.out, "mixed", 2, {}, check)
        self.assertEqual(sorted(seen), sorted(expected))
        self.assertFalse((self.out / "LoadGrant.lean").exists())

    def test_extraction_failure_reaches_verifier(self):
        with (
            patch("fabric_proof.cache_certificates", side_effect=ValueError("failed translation")),
            self.assertRaisesRegex(ValueError, "failed translation"),
        ):
            system.verified_build(self.out, "mixed", 2, {}, self.lean)
        self.assertFalse((self.out / "Global.lean").exists())

    def test_module_limit(self):
        with patch.object(system.os, "cpu_count", return_value=4):
            for value, expected in (("1", 1), ("3", 3), ("9", 4)):
                with patch.dict(system.os.environ, FC_LEAN_JOBS=value):
                    self.assertEqual(system.lean_workers(), expected)
        for value in ("", "0", "10", "-1", "auto"):
            with patch.dict(system.os.environ, FC_LEAN_JOBS=value), self.assertRaisesRegex(ValueError, "FC_LEAN_JOBS"):
                system.lean_workers()

    def test_cache_dependencies_can_advance_during_translation(self):
        # Deliver a consumer before its import. A single Lean worker must
        # still be able to finish both before the last translator returns.
        finished = Event()
        calls = []

        def check(out, name, code, *, module=False, export=True):
            if name in ("Buffers.lean", "BufferGraph.lean"):
                self.assertTrue(export, "a later projection can still add consumers")
                calls.append(name)
                if name == "BufferGraph.lean":
                    finished.set()
            self.lean(out, name, code)

        def cache(src, *, extracted, shared_only=False):
            self.assertFalse(shared_only)
            result = {k: k for k in system.cache_proofs(["rocket", "boom"])}
            result["BufferGraph.lean"] = "import Buffers"
            for name in ("BufferGraph.lean", "Buffers.lean"):
                extracted(name, result[name])
            self.assertTrue(finished.wait(5), "dependent proof stalled behind extraction")
            result["LoadGrant.lean"] = "import BufferGraph"
            return result

        with patch("fabric_proof.cache_certificates", cache), patch.dict(system.os.environ, FC_LEAN_JOBS="1"):
            system.verified_build(self.out, "mixed", 2, {}, check)
        self.assertEqual(calls, ["Buffers.lean", "BufferGraph.lean"])

    def test_reject_unlisted_or_duplicate_translations(self):
        for extra in ("Permission.lean", "Unexpected.lean"):
            def cache(src, *, extracted, shared_only=False):
                self.assertFalse(shared_only)
                extracted("Permission.lean", "first")
                extracted(extra, "second")
                return {}

            with (
                self.subTest(extra=extra),
                patch("fabric_proof.cache_certificates", cache),
                self.assertRaisesRegex(ValueError, "Unexpected or duplicate"),
            ):
                system.verified_build(self.out, "mixed", 2, {}, self.lean)

    def test_failing_obligation(self):
        def reject(out, name, code, *, module=False, export=True):
            if name == "Monitor.lean":
                raise RuntimeError("invalid monitor")
            self.lean(out, name, code)

        with self.assertRaisesRegex(RuntimeError, "invalid monitor"):
            system.verified_build(self.out, "mixed", 2, {}, reject)
        self.assertFalse((self.out / "Atomic.lean").exists())

    def test_no_fabric(self):
        (self.out / "fabric.json").write_text("{}")
        system.verify(self.out, "boom", 1, self.lean)
        self.assertFalse(self.checked)
        self.assertFalse(self.caches)
        self.assertEqual([p.name for p in self.out.glob("*.lean")], ["Platform.lean"])


if __name__ == "__main__":
    unittest.main()
