#!/usr/bin/env python3
"""All Lean certificates must participate in matched system benchmarks."""

import hashlib
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
from bench_revision import compare
from bench_system import (
    BOOM_PROOFS,
    BoomReset,
    CACHE_PROOFS,
    FABRIC_PROOFS,
    backend_report,
    system_digest,
    synthesis_digest,
)
from bench_views import check_sources
from profile_lean import collect


class SystemDigestTest(unittest.TestCase):
    def test_native_synthesis_scope(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            proofs = sorted(FABRIC_PROOFS | CACHE_PROOFS | {"Platform.lean"})
            names = [*proofs, "BoomTile.sv", "filelist.f", "bootrom.bin",
                     "fabric.json", "system.dtb", "system.dts"]
            for name in names:
                (root / name).write_bytes(name.encode())
            stages = {"boom": {"backend": "hw", "synthesis_only": True},
                      "NativePlatform": {"backend": "hw"}}
            scope = {"linked_import": True, "shared_fabric_and_wiring": True,
                     "private_cache_and_core": False, "firrtl_equivalence": False}

            def save():
                (root / "backend.json").write_text(json.dumps(
                    {"requested": "hw-synth", "stages": stages, "verification": scope}))
                info = {"rtl": ["BoomTile.sv"], "core": "boom", "harts": 64, "lean": proofs,
                        "sha256": {n: hashlib.sha256((root / n).read_bytes()).hexdigest()
                                   for n in [*names, "backend.json"]}}
                (root / "manifest.json").write_text(json.dumps(info))

            save()
            synthesis_digest(root)
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)
            for key, value in (("backend", "fast"), ("fallback", "memory"), ("reference", "release")):
                original = stages["NativePlatform"]
                stages["NativePlatform"] = original | {key: value}
                save()
                with self.assertRaisesRegex(RuntimeError, "backend audit"):
                    synthesis_digest(root)
                stages["NativePlatform"] = original
            scope["firrtl_equivalence"] = True
            save()
            with self.assertRaisesRegex(RuntimeError, "backend audit"):
                synthesis_digest(root)
            scope["firrtl_equivalence"] = False
            save()
            (root / "Wiring.lean").unlink()
            with self.assertRaisesRegex(RuntimeError, "proof set"):
                synthesis_digest(root)

    @patch.dict(os.environ, {"FC_BACKEND": "hw-only"})
    def test_native_full_scope(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            proofs = sorted(FABRIC_PROOFS | CACHE_PROOFS | BOOM_PROOFS | {"Platform.lean"})
            self.assertEqual(len(proofs), 67)
            self.assertEqual(len(BOOM_PROOFS), 41)
            stages = {"boom": {"backend": "hw", "synthesis_only": True},
                      "NativePlatform": {"backend": "hw"}}
            audit = {"requested": "hw-only", "stages": stages}
            names = ["BoomTile.sv", "filelist.f", "bootrom.bin", "fabric.json", "system.dtb", "system.dts"]
            for name in names + proofs:
                (root / name).write_bytes(name.encode())

            def save():
                (root / "backend.json").write_text(json.dumps(audit))
                info = {"rtl": ["BoomTile.sv"], "core": "boom", "harts": 64, "lean": proofs,
                        "sha256": {n: hashlib.sha256((root / n).read_bytes()).hexdigest()
                                   for n in [*names, *proofs, "backend.json"]}}
                (root / "manifest.json").write_text(json.dumps(info))

            save()
            self.assertEqual(backend_report(root), audit)
            with self.assertRaisesRegex(RuntimeError, "deterministic reset"):
                backend_report(root, deterministic=True)
            with patch.object(BoomReset, "LINKED", hashlib.sha256(b"BoomTile.sv").hexdigest()):
                audit["reset"] = BoomReset.expected()
                save()
                self.assertEqual(backend_report(root, deterministic=True), audit)
                with self.assertRaisesRegex(RuntimeError, "Unexpected reset"):
                    backend_report(root)
                for field in ("linked_sha256", "source_sha256", "reapplied"):
                    audit["reset"] = BoomReset.expected() | {field: False}
                    save()
                    with self.assertRaisesRegex(RuntimeError, "deterministic reset"):
                        backend_report(root, deterministic=True)
                del audit["reset"]
            stages["boom"]["reference"] = "release"
            save()
            with self.assertRaisesRegex(RuntimeError, "full-proof audit"):
                backend_report(root)
            del stages["boom"]["reference"]
            proofs.remove("TagBits.lean")
            (root / "TagBits.lean").unlink()
            save()
            with self.assertRaisesRegex(RuntimeError, "full-proof audit"):
                backend_report(root)

    def test_backend_audit(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(os.environ, FC_BACKEND="auto"):
            root = Path(folder)
            stage = {"backend": "fast", "fallback": "memory"}
            report = {"requested": "auto", "stages": {"boom": stage, "NativePlatform": stage}}

            def save():
                data = json.dumps(report).encode()
                (root / "backend.json").write_bytes(data)
                info = {"lean": [], "sha256": {"backend.json": hashlib.sha256(data).hexdigest()}}
                (root / "manifest.json").write_text(json.dumps(info))

            save()
            self.assertEqual(backend_report(root), report)
            (root / "backend.json").write_text("{}")
            with self.assertRaisesRegex(RuntimeError, "Manifest"):
                backend_report(root)
            del stage["fallback"]
            save()
            with self.assertRaisesRegex(RuntimeError, "fallback"):
                backend_report(root)
            stage.update(backend="hw", proof="HWEquiv.lean")
            save()
            with self.assertRaisesRegex(RuntimeError, "equivalence"):
                backend_report(root)

    def test_lean_profile_coverage(self):
        rows = [{"module": "A.lean", "cpu_seconds": 1}, {"module": "B.lean", "cpu_seconds": 2}]
        names = ["A.lean", "B.lean"]
        self.assertEqual(collect(names, rows), rows[::-1])
        for invalid in (rows[:1], rows + rows[:1], [rows[0], rows[0]]):
            with self.assertRaisesRegex(ValueError, "Lean process"):
                collect(names, invalid)

    def test_isolated_views(self):
        with tempfile.TemporaryDirectory() as folder:
            old, new = Path(folder) / "old", Path(folder) / "new"
            for path in (old, new):
                path.mkdir()
                for name in (*BOOM_PROOFS, *CACHE_PROOFS, *FABRIC_PROOFS, "Platform.lean"):
                    (path / name).write_text("def f := 1\n")
            view, shared = new / "Permission.lean", new / "Slot.lean"
            view.write_text("noncomputable def f := 1\n")
            check_sources(old, new)
            shared.write_text("noncomputable def f := 1\n")
            with self.assertRaisesRegex(ValueError, "Shared import"):
                check_sources(old, new)
            shared.write_text("def f := 1\n")
            view.write_text("noncomputable def f := 2\n")
            with self.assertRaisesRegex(ValueError, "Permission.lean"):
                check_sources(old, new)
            view.unlink()
            with self.assertRaisesRegex(ValueError, "same 67"):
                check_sources(old, new)

    def test_revision_pairing(self):
        # A proof optimization can change proof terms. Require identical
        # hardware across checkouts and deterministic products within each.
        def row(version, cost):
            keys = ("wall_seconds", "cpu_seconds", "peak_rss_bytes", "rss_byte_seconds")
            return {
                "version": version,
                "spec_sha256": "spec",
                "hardware_sha256": "rtl",
                "proofs": ["one.lean"],
                "lean_workers": 3,
                "system_sha256": version,
                "generator_sha256": "generator",
                "usage": dict.fromkeys(keys, cost),
            }

        runs = [row("old", 3), row("current", 2), row("current", 1), row("old", 4)]
        self.assertEqual(compare(runs)["current"]["wall_seconds"], 1.5)
        refs = {v: {"sha256": v, "generator_sha256": "generator"} for v in ("old", "current")}
        self.assertEqual(compare(runs, refs), compare(runs))
        # A stale binary can reproduce the wrong product consistently.
        for key in ("system_sha256", "generator_sha256"):
            mixed = [r if r["version"] == "current" else r | {key: "current"} for r in runs]
            with self.subTest(reference=key), self.assertRaisesRegex(RuntimeError, f"old {key}"):
                compare(mixed, refs)
        for key in ("spec_sha256", "hardware_sha256", "proofs", "lean_workers",
                    "system_sha256", "generator_sha256"):
            with self.subTest(field=key), self.assertRaisesRegex(RuntimeError, key):
                compare(runs[:-1] + [runs[-1] | {key: None}])

    def test_proof_coverage(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            info = {"rtl": ["Top.sv"], "lean": ["Platform.lean"], "sha256": {}}

            def save(name, data):
                (root / name).write_bytes(data)
                info["sha256"][name] = hashlib.sha256(data).hexdigest()
                (root / "manifest.json").write_text(json.dumps(info))

            for name in (
                "Top.sv",
                "filelist.f",
                "bootrom.bin",
                "fabric.json",
                "system.dtb",
                "system.dts",
                "Platform.lean",
            ):
                save(name, name.encode())
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)
            for name in sorted(FABRIC_PROOFS):
                info["lean"].append(name)
                save(name, name.encode())
            # A manifest omitting every cache obligation must not pass
            # merely because its own list and on-disk files agree.
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)
            for name in sorted(CACHE_PROOFS):
                info["lean"].append(name)
                save(name, name.encode())
            original = system_digest(root)
            save("Coherence.lean", b"changed")
            changed = system_digest(root)
            self.assertNotEqual(original, changed)
            proof = root / "Extra.lean"
            proof.write_bytes(b"first")
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)
            info["lean"].append(proof.name)
            save(proof.name, b"first")
            first = system_digest(root)
            self.assertNotEqual(first, changed)
            save(proof.name, b"second")
            self.assertNotEqual(first, system_digest(root))
            info["rtl"].append("NativeAXI4TL.sv")
            save("NativeAXI4TL.sv", b"bridge")
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)
            info["lean"].append("Bridge.lean")
            save("Bridge.lean", b"arbitration")
            self.assertNotEqual(first, system_digest(root))
            info["rtl"].append("BoomTile.sv")
            save("BoomTile.sv", b"tile")
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)
            for name in sorted(BOOM_PROOFS):
                info["lean"].append(name)
                save(name, name.encode())
            self.assertNotEqual(first, system_digest(root))
            proof = root / "Fabric.lean"
            proof.write_bytes(b"unrecorded")
            with self.assertRaisesRegex(RuntimeError, "Fabric.lean"):
                system_digest(root)
            proof.unlink()
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)


if __name__ == "__main__":
    unittest.main()
