"""Compare the segmented traversal against Lean's ordinary whole-import traversal."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from boom_axioms import Reader, SDK, audit, binding, captured, check_inputs, compare_native, digest, reviewed
import build
import flat_graphs
import original_boom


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

    def test_unsupported_native_evaluation(self):
        with self.assertRaisesRegex(ValueError, "requires 1 native evaluation axiom"):
            audit(self.reader, self.objects, ["clean"], require_kernel=True)
        with patch("boom_axioms.BANK_ROOTS", ["clean"]):
            with self.assertRaisesRegex(ValueError, "requires 1 native evaluation axiom"):
                audit(self.reader, self.objects, ["clean"])
        with self.assertRaisesRegex(ValueError, "unreviewed native"):
            reviewed(
                "BoomFabric",
                ["ax_1", "native_decide", "_native", "checked", "BoomFabric", 0, "BoomFabric", "_private"],
                [
                    ["Eq"],
                    ["Bool"],
                    ["decide", "Decidable"],
                    ["check", "BoomFabric"],
                    ["true", "Bool"],
                    ["instDecidableEqBool"],
                ],
            )

    def test_no_native_regression(self):
        def report(names, indices):
            return dict(local_axioms=names, theorems=[
                dict(theorem=name, local_axiom_indices=idx) for name, idx in indices.items()
            ])

        old = report(["a", "b"], {"left": [0], "right": [1]})
        compare_native(report(["b"], {"left": [], "right": [0]}), old)
        with self.assertRaisesRegex(ValueError, "left gained"):
            compare_native(report(["b"], {"left": [0], "right": []}), old)
        with self.assertRaisesRegex(ValueError, "missing audit root right"):
            compare_native(report([], {"left": []}), old)
        with self.assertRaisesRegex(ValueError, "new native dependencies"):
            compare_native(report(["c"], {"left": [], "right": [], "extra": [0]}), old)

    def test_export_bindings(self):
        with TemporaryDirectory() as tmp:
            soc = Path(tmp)
            tile = soc / "tile"
            tile.mkdir()
            for side in ("hw", "firrtl"):
                for ext in ("ssa", "ops", "json"):
                    (soc / f"{side}.{ext}").write_text(ext)
            private = [side + "." + ext for side in ("hw", "firrtl") for ext in ("ssa", "ops")]
            for name in private:
                (tile / name).write_text(name)
            full = tile / "BoomFullTrace.lean"
            full.write_text("import Init")
            inventory = original_boom.READER.with_name("BoomPipeLink.lean")
            slots = soc / inventory.name
            checked = build.module_source(inventory.read_text(), compact=False)
            slots.write_text(checked)
            for name in (*flat_graphs.FILES, *original_boom.FILES):
                (soc / name).write_text(name)
            (soc / "BoomSoC.json").write_text(json.dumps({
                "ssa_sha256": {k: digest(soc / (k + ".ssa")) for k in ("hw", "firrtl")},
                "program_sha256": digest(soc / "hw.ops"),
                "controller_abi_sha256": digest(soc / "hw.json"),
                "private_sha256": {name: digest(tile / name) for name in private},
                "proofs_sha256": {full.name: digest(full), slots.name: digest(slots)},
                "original_rtl": {"reader_sha256": digest(original_boom.READER)},
                "rtl_sha256": {k: {n: digest(soc / f"{k}.{n}") for n in original_boom.SOURCES}
                               for k in ("hw", "firrtl")},
                "packed_rtl": {
                    "reader_sha256": digest(flat_graphs.READER),
                    "sha256": {n: digest(soc / n) for n in flat_graphs.FILES},
                },
            }))
            check_inputs(tile, soc)
            slots.write_text(checked.replace("18135", "18136"))
            with self.assertRaisesRegex(ValueError, "stale registered read inventory"):
                check_inputs(tile, soc)
            slots.write_text(checked)
            for name in original_boom.FILES:
                (soc / name).write_text("changed")
                with self.assertRaisesRegex(ValueError, "stale original RTL"):
                    check_inputs(tile, soc)
                (soc / name).write_text(name)
            for name in flat_graphs.FILES:
                (soc / name).write_text("changed")
                with self.assertRaisesRegex(ValueError, "stale packed RTL"):
                    check_inputs(tile, soc)
                (soc / name).write_text(name)
            (soc / "firrtl.ssa").write_text("mutated")
            with self.assertRaisesRegex(ValueError, "stale controller export"):
                check_inputs(tile, soc)
            (soc / "firrtl.ssa").write_text("ssa")
            (tile / "hw.ssa").write_text("mutated")
            with self.assertRaisesRegex(ValueError, "stale private export"):
                check_inputs(tile, soc)
            (tile / "hw.ssa").write_text("hw.ssa")
            full.write_text("import Std")
            with self.assertRaisesRegex(ValueError, "stale SoC proof"):
                check_inputs(tile, soc)

    def test_original_file_dependencies(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name in original_boom.FILES:
                (folder / name).write_text(name)
            edges = folder / "edges"
            edges.write_text("edges")
            objects = []
            for name in ("BoomSource", "BoomElision", "BoomChannelsText", "BoomStatusText",
                         "BoomROBText", "BoomFIFOText", "BoomMemorySource", "BoomFabricSource",
                         "BoomBus", "BoomReadSV", "BoomMore", "BoomInboundText",
                         "BoomManager", "BoomDevices", "BoomWriters"):
                obj = folder / f"{name}.olean"
                obj.with_suffix(".lean").write_text("proof")
                obj.write_text("checked")
                record = binding(obj, edges)
                expected = {
                    "BoomFabricSource": ("NativeResponses.sv",),
                    "BoomBus": ("NativeMemory.sv",),
                    "BoomManager": ("NativeFabric.sv",),
                    "BoomDevices": ("NativeDevices.sv", "NativePlatform.sv"),
                }.get(name, ("BoomTile.sv",))
                for file in original_boom.FILES:
                    if file.endswith(expected):
                        self.assertEqual(record[file], digest(folder / file))
                    else:
                        self.assertNotIn(file, record)
                objects.append(obj)
            newer = max(obj.stat().st_mtime_ns for obj in objects) + 2_000_000_000
            for file in original_boom.FILES:
                os.utime(folder / file, ns=(newer, newer))
            for obj in objects:
                with self.assertRaisesRegex(ValueError, "stale Lean input"):
                    binding(obj, edges)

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
