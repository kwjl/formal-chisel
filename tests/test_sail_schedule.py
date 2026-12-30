"""Fail closed when scheduling local Lean proofs or grouping RTL views."""

import subprocess
import sys
import tempfile
import unittest
from graphlib import CycleError
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cold/sail"))
import check_modules
import sail_boom_views as views


class SailSchedule(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def source(self, name, deps=""):
        src = self.root / (name + ".lean")
        src.write_text(deps)
        return src

    def test_dependencies(self):
        files = [
            self.source("Top", "import Left\npublic import Right"),
            self.source("Right", "import Base"),
            self.source("Left", "import Base"),
            self.source("Base", "import Std.Tactic.BVDecide"),
        ]
        checked = []

        def run(cmd, *, check):
            self.assertTrue(check)
            self.assertEqual(cmd[-2], cmd[-1].with_suffix(".olean"))
            checked.append(cmd[-1].stem)

        with patch.object(check_modules.subprocess, "run", run):
            check_modules.schedule(self.root, files, 3)
        self.assertEqual(checked[0], "Base")
        self.assertCountEqual(checked[1:3], ["Left", "Right"])
        self.assertEqual(checked[3:], ["Top"])

    def test_invalid_inputs(self):
        a = self.source("A", "import B")
        b = self.source("B", "import A")
        with self.assertRaises(CycleError):
            check_modules.schedule(self.root, [a, b], 2)
        for files in ([a, a], [self.source("GeneratedCheck")], [self.source("A.B")]):
            with self.assertRaises(ValueError):
                check_modules.schedule(self.root, files, 2)
        a.with_suffix(".olean").touch()
        with self.assertRaises(ValueError):
            check_modules.schedule(self.root, [a], 1)

    def test_dependency_failure(self):
        files = [self.source("Top", "import Bad"), self.source("Bad")]
        error = subprocess.CalledProcessError(1, "lean")
        with (
            patch.object(check_modules.subprocess, "run", side_effect=error) as run,
            self.assertRaises(subprocess.CalledProcessError),
        ):
            check_modules.schedule(self.root, files, 2)
        run.assert_called_once()
        self.assertEqual(run.call_args.args[0][-1], files[1])

    def test_view_partition(self):
        (self.root / "BoomTile.sv").write_bytes(b"input")
        modules = [views.sail_boom_operands, views.sail_checkpoint, views.sail_issue, views.sail_freelist]
        names = ["BoomOperandViews", "CheckpointViews", "IssueViews", "FreeListViews"]
        labels = ["operands", "capture", "issue", "allocate"]
        for mod, label in zip(modules, labels, strict=True):
            path = (label, {}, {}, "top")
            self.enterContext(patch.object(mod, "paths", return_value=[path, path]))
        self.enterContext(patch.object(views.sail_boom_operands, "reject_crossed"))
        blocks = [f"def {k} := 0\n" for k in labels]
        with patch.dict(sys.modules, comb_proof=SimpleNamespace(extract=lambda *a, **k: "".join(blocks))):
            views.boom_views(self.root, self.root)
            for name, block in zip(names, blocks, strict=True):
                src = (self.root / (name + ".lean")).read_text()
                self.assertIn(block, src)
                self.assertEqual(src.count("def "), 1)
            for bad in (blocks[:-1], blocks[::-1], blocks * 2, ["garbage\n", *blocks]):
                with (
                    self.assertRaises(ValueError),
                    patch.object(sys.modules["comb_proof"], "extract", return_value="".join(bad)),
                ):
                    views.boom_views(self.root, self.root)
            modules[-1].paths.return_value = modules[0].paths.return_value
            with self.assertRaisesRegex(ValueError, "conflicting"):
                views.boom_views(self.root, self.root)


if __name__ == "__main__":
    unittest.main()
