#!/usr/bin/env python3
"""All Lean certificates must participate in matched system benchmarks."""

import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/chipyard"))
from bench_system import FABRIC_PROOFS, system_digest


class SystemDigestTest(unittest.TestCase):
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
            original = system_digest(root)
            proof = root / "Extra.lean"
            proof.write_bytes(b"first")
            with self.assertRaisesRegex(RuntimeError, "Lean proof set"):
                system_digest(root)
            info["lean"].append(proof.name)
            save(proof.name, b"first")
            first = system_digest(root)
            self.assertNotEqual(first, original)
            save(proof.name, b"second")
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
