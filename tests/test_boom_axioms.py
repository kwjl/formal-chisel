"""Compare the segmented traversal against Lean's ordinary whole-import traversal."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from boom_axioms import Reader, SDK, audit, captured, reviewed
import build


class AuditTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = root = Path(tmp.name)
        cls.reader = Reader(root)
        with patch.dict(os.environ, FC_LEAN_MODULES="1", LEAN="", LEAN_SYSROOT=""):
            build.lean(
                root,
                "Leaf.lean",
                """import Std.Tactic.BVDecide
namespace Leaf
theorem equal (x y : BitVec 8) : x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by bv_decide
private axiom assumed : False
opaque hidden : False := assumed
end Leaf
""",
                module=True,
            )
            build.lean(
                root,
                "Parent.lean",
                """import Leaf
theorem clean (x y : BitVec 8) : y + x = (y ^^^ x) + ((y &&& x) <<< 1) := Leaf.equal y x
theorem bad : False := Leaf.hidden
""",
                module=True,
            )
        cls.objects = [root / "Leaf.olean", root / "Parent.olean"]
        ref = root / "Check.lean"
        ref.write_text("""import Parent
import Lean
open Lean in
run_cmd do
  let ax ← collectAxioms ``clean
  IO.println (toJson (ax.map Name.toString)).compress
""")
        cls.expected = json.loads(
            subprocess.check_output(
                [SDK / "bin/lean", ref], env=dict(os.environ, LEAN_PATH=str(root)), text=True
            )
        )
        for obj in cls.objects:
            cls.reader.extract(obj)
            obj.with_suffix(".olean.private").unlink()

    def test_same_as_builtin(self):
        results = audit(self.reader, self.objects, ["clean"])
        (item,) = results["theorems"]
        actual = [results["local_axioms"][i] for i in item["local_axiom_indices"]]
        self.assertCountEqual(self.expected, actual + item["sdk_axioms"])
        self.assertEqual(item["native_checks"], {"bv_decide": 1})

    def test_hidden_axiom_rejected(self):
        with self.assertRaisesRegex(ValueError, "unexpected axiom .*assumed"):
            audit(self.reader, self.objects, ["bad"])

    def test_missing_module_rejected(self):
        with self.assertRaises(subprocess.CalledProcessError) as error:
            audit(self.reader, self.objects[1:], ["clean"])
        self.assertIn("unresolved Leaf.equal", error.exception.stderr)

    def test_changed_edges_rejected(self):
        obj = self.objects[0]
        edges = captured(obj)
        data = edges.read_bytes()
        try:
            edges.write_bytes(data + b"\n")
            with self.assertRaisesRegex(ValueError, "stale"):
                captured(obj)
        finally:
            edges.write_bytes(data)

    def test_disguised_axiom_rejected(self):
        with self.assertRaisesRegex(ValueError, "unreviewed native"):
            reviewed(
                "Leaf",
                ["ax_1", "bv_decide", "_native", "equal", "Leaf", 0, "Leaf", "_private"],
                [["False"]],
            )


if __name__ == "__main__":
    unittest.main()
