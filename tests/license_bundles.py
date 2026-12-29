"""Offline checks for the distribution metadata, including pre-notice archives."""
import hashlib
import json
import sys
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
import build
import generator
import licensing


def check(work):
    for core in build.SYSTEM:
        content = licensing.bundle([core])
        assert (ROOT / "LICENSE").read_bytes() in content
        assert (ROOT / "NOTICE").read_bytes() in content
        assert (b"REVIEW REQUIRED" in content) == (core in {"shuttle", "shuttle3", "cva6"})
        assert (b"LICENSE.spinal-lib" in content) == (core == "vexii")
        assert (b"CREDITS.md" in content) == (core == "ibex")
        assert (b"riscv-sodor@" in content) == core.startswith("sodor")
    extra = work / "notice"
    extra.write_bytes(b"External test attribution")
    child = licensing.bundle(extra=extra)
    parent = licensing.bundle(["cva6", "ibex"], [child, child])
    assert parent.count(extra.read_bytes()) == 1
    assert parent == licensing.bundle(["ibex", "cva6"], [child])

    path = work / "lib.fcgen"
    for version, damaged in [(generator.OLD_FORMAT, False), (generator.FORMAT, True)]:
        payload = {"module.ir": b"test"}
        if damaged:
            payload[licensing.BUNDLE] = child
        meta = dict(format=version, top="Test", sha256={k: generator.sha(v) for k, v in payload.items()})
        with zipfile.ZipFile(path, "w") as archive:
            archive.writestr("generator.json", json.dumps(meta))
            for k, v in payload.items():
                archive.writestr(k, v[:-1] if k == licensing.BUNDLE else v)
        if damaged:
            try:
                generator.read_generator(path)
            except ValueError as e:
                assert "checksum mismatch for FC-LICENSES.txt" in str(e)
            else:
                raise AssertionError("accepted damaged notices")
        else:
            assert generator.read_generator(path) == meta

    out, dest = work / "out", work / "product"
    out.mkdir()
    (out / "filelist.f").write_text("Tile.sv\n")
    (out / "Tile.sv").write_text("module Tile; endmodule\n")
    build.publish(out, dest, "shuttle3", 1, "Tile", "native")
    data = (dest / licensing.BUNDLE).read_bytes()
    assert b"REVIEW REQUIRED" in data
    assert json.loads((dest / "manifest.json").read_text())["sha256"][licensing.BUNDLE] == hashlib.sha256(data).hexdigest()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
    print("PASS license bundles, legacy archives, integrity and product manifests")
