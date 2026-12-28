#!/usr/bin/env python3
"""Verify relocatable generator input, configuration reuse and rejection paths."""

import filecmp
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / ".tools/upstream"
COMPILER = ROOT / ".tools/cold/chisel"


def test(work):
    def invoke(*args, fail=None):
        # The only accessible compiler on this path is the installed native tool.
        env = dict(os.environ, PATH=str(work), JAVA_HOME=str(work), JDK_JAVA_OPTIONS="--invalid")
        proc = subprocess.run([COMPILER, *args], cwd=work, env=env, text=True, capture_output=True)
        if fail is not None:
            if proc.returncode <= 0 or fail not in proc.stderr:
                raise AssertionError((args, proc.returncode, proc.stderr))
        elif proc.returncode:
            raise AssertionError((args, proc.stderr))
        return proc.stdout

    source = work / "inputs"
    for folder in ("rocket-chip/src/main", "boom/src/main/scala/v4",
                   "hardfloat/hardfloat/src/main/scala", "chisel/src/chisel3"):
        shutil.copytree(SOURCES / folder, source / folder)
    first, second = work / "first.bin", work / "second.bin"
    entries = {"boom.scala": ROOT / "cold/src/main/scala/Elaborate.scala",
               "rocket.scala": ROOT / "examples/RocketBoundary.scala",
               "large.json": ROOT / "cold/meta/large.json"}
    extra = [item for pair in entries.items() for item in pair]
    invoke("--compile-library", source, first, *extra)
    invoke("--compile-library", SOURCES, second, *extra)
    original = first.read_bytes()
    assert original == second.read_bytes() and str(work).encode() not in original

    # Every CDE invocation starts at its own specification. The compiled
    # definitions only change if the generator library itself is rebuilt.
    small = "new WithNLargeBooms(1)"
    mixed = "new WithNLargeBooms(2) ++ new WithNBigCores(3)"
    expected = invoke("--config", source, mixed)
    mixin = source / "boom/src/main/scala/v4/common/config-mixins.scala"
    start, marker, rest = mixin.read_text().partition("class WithNLargeBooms")
    assert marker and "numRobEntries = 96" in rest
    mixin.write_text(start + marker + rest.replace("numRobEntries = 96", "numRobEntries = 120", 1))
    invoke("--compile-library", source, second)
    changed = invoke("--config", source, small)
    assert json.loads(changed)["tiles"][0]["tileParams"]["core"]["numRobEntries"] == 120
    mixin.write_text("class Broken {")
    invoke("--compile-library", source, first, fail="unclosed group")
    assert first.read_bytes() == original
    shutil.rmtree(source)

    virtual = work / "no-such-tree"

    def query(lib, spec, **options):
        return invoke("--library", lib, virtual, "--config", virtual, spec, **options)

    assert query(first, mixed) == expected
    assert query(second, small) == changed
    one = json.loads(query(first, small))
    assert one["numTiles"] == 1 and one["tiles"][0]["tileParams"]["core"]["numRobEntries"] == 96
    # Neither the upstream tree nor the benchmark harnesses need to be
    # available to the runtime. Compare complete tile events and parameters.
    for entry in ("boom.scala", "rocket.scala"):
        def elaborate(label, command, root, design, profile):
            report, events = work / f"{label}.json", work / f"{label}.fcb"
            invoke(*command, "--system-tile", root, design, profile, report, events, "64")
            return report, events

        reference = elaborate("source", [], SOURCES, entries[entry], entries["large.json"])
        compiled = elaborate("compiled", ["--library", first, virtual], virtual,
                             virtual / entry, virtual / "large.json")
        for a, b in zip(reference, compiled):
            assert filecmp.cmp(a, b, shallow=False), f"compiled {entry} differs at {a.suffix}"
            a.unlink()
            b.unlink()
    assert not virtual.exists()
    # Even if a live file appears under the mount, absent units must fail.
    virtual.mkdir()
    (virtual / "missing.scala").write_text("val unused = 1")
    invoke("--library", first, virtual, "--fabric", virtual / "missing.scala", "1024", "1",
           fail="missing unit")

    # Reject malformed envelopes before resolving CDE or falling back to disk.
    for damaged, message in (
        (b"?" + original[1:], "unsupported format"),
        (original[:-1], "truncated"),
        (original + b"?", "trailing data"),
        (original.replace(b"boom/src/", b"../x/src/", 1), "non-local path"),
    ):
        second.write_bytes(damaged)
        query(second, small, fail=message)
    print("PASS reusable upstream library, fresh CDE, relocation, source edits and malformed IR")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="fc-library-") as folder:
        test(Path(folder))
