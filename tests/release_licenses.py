"""Offline checks for opt-in dependency resolution and public product rejection."""
import argparse
import json
import os
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "cold/chipyard")]
import build
import cva6
import generator
import licensing
import release_licenses as release
import shuttle
import sources


class ReleaseTests(unittest.TestCase):
    def test_selection(self):
        for reference, native in [(False, False), (True, False), (False, True)]:
            args = argparse.Namespace(cores=None, system_reference=reference, native_system=native,
                                      include_boom64=False, harts=None)
            names = {name for name, _ in build.configurations(args)}
            self.assertTrue({"boom", "rocket", "ibex"} <= names)
            self.assertFalse(names.intersection(sources.EXTERNAL))
            with patch.dict(os.environ, FC_EXTERNAL_CORES=""):
                for name in sources.EXTERNAL:
                    args.cores = [name]
                    with self.assertRaisesRegex(ValueError, "FC_EXTERNAL_CORES"):
                        build.configurations(args)

    def test_no_download_or_cache_fallback(self):
        with tempfile.TemporaryDirectory() as d, patch("sources.subprocess.run") as run:
            for pin in [shuttle.PIN, cva6.WRAPPER]:
                with patch.dict(os.environ, FC_EXTERNAL_CORES=""):
                    with self.assertRaisesRegex(ValueError, "FC_EXTERNAL_CORES"):
                        sources.source(*pin)
                with patch.dict(os.environ, FC_EXTERNAL_CORES=d):
                    with self.assertRaisesRegex(ValueError, "authorized external archive"):
                        sources.source(*pin)
                    (Path(d) / f"{pin[0]}-{pin[2]}.tgz").write_bytes(b"wrong archive")
                    with self.assertRaisesRegex(ValueError, "Bad checksum"):
                        sources.source(*pin)
            run.assert_not_called()

    def test_release(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            out = root / "new"
            out.mkdir()
            (out / "filelist.f").write_text("Tile.sv\n")
            (out / "Tile.sv").write_text("module Tile; endmodule\n")
            dest = root / "published"
            build.publish(out, dest, "rocket", 1, "Tile", "native")
            release.check_product(dest)
            for name in ("ibex", "sodor1", "vexii"):
                out.mkdir()
                (out / "filelist.f").write_text("Tile.sv\n")
                (out / "Tile.sv").write_text("module Tile; endmodule\n")
                build.publish(out, root / name, name, 1, "Tile", "native")
                release.check_product(root / name)
            (dest / "Tile.sv").write_text("tamper")
            with self.assertRaisesRegex(ValueError, "checksum"):
                release.check_product(dest)
            archive = root / "test.fcgen"
            for core in ("rocket", "cva6", "shuttle", "shuttle3"):
                payload = {"module.ir": b"test", licensing.BUNDLE: licensing.bundle([core])}
                meta = dict(format=generator.FORMAT, top="Tile",
                            sha256={k: generator.sha(v) for k, v in payload.items()})
                with zipfile.ZipFile(archive, "w") as z:
                    z.writestr("generator.json", json.dumps(meta))
                    for key, value in payload.items():
                        z.writestr(key, value)
                if core == "rocket":
                    release.check_product(archive)
                else:
                    with self.assertRaises(ValueError):
                        release.check_product(archive)


if __name__ == "__main__":
    unittest.main()
