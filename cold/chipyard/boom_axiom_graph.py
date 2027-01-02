"""Keep Lean's private declaration dependencies while releasing large proof bodies."""

import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
SDK = ROOT / ".tools/sail/lean"
SOURCE = ROOT / "formal/BoomAxioms.lean"


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def command(*args, **kwargs):
    # Load only the pinned SDK. The reader obtains the generated declarations
    # from explicit paths, never an ambient LEAN_PATH or a different build.
    env = dict(
        os.environ,
        PATH=str(SDK / "bin") + os.pathsep + os.environ["PATH"],
        LEAN_SYSROOT=str(SDK),
        LEAN_PATH="",
        LEAN_ABORT_ON_PANIC="1",
        LEAN_NUM_THREADS="1",
    )
    return subprocess.run(args, env=env, check=True, **kwargs)


class Reader:
    def __init__(self, work):
        self.exe = work / "boom-axioms"
        c = work / "BoomAxioms.c"
        command(SDK / "bin/lean", "-DwarningAsError=true", "--root=" + str(SOURCE.parent), "-c", c, SOURCE)
        command(
            SDK / "bin/leanc",
            "-Wl,-rpath," + str(SDK / "lib/lean"),
            "-O2",
            "-o",
            self.exe,
            "-leanshared",
            c,
        )

    def extract(self, obj):
        folder = obj.parent / "axiom-edges"
        folder.mkdir(exist_ok=True)
        edges = folder / (obj.stem + ".jsonl")
        with TemporaryDirectory(dir=folder) as tmp:
            data = Path(tmp) / edges.name
            with data.open("wb") as stream:
                command(self.exe, obj, stdout=stream)
            if not data.stat().st_size:
                raise ValueError(f"no private declarations in {obj}")
            data.replace(edges)
        edges.with_suffix(".json").write_text(json.dumps(binding(obj, edges), sort_keys=True) + "\n")
        return edges

    def traverse(self, paths, roots):
        manifest = self.exe.parent / "manifest"
        manifest.write_text("".join(str(p) + "\n" for p in paths))
        proc = command(self.exe, manifest, *roots, capture_output=True, text=True)
        lines = proc.stdout.splitlines()
        reports = [json.loads(line) for line in lines]
        if [r["theorem"] for r in reports] != roots:
            raise ValueError("incomplete Lean dependency traversal")
        return reports


# Direct capture dependencies, including both independently emitted
# platform writers. Downstream consumers depend on the checked modules.
SOURCE_INPUTS = {
    **dict.fromkeys((
        "BoomSource", "BoomElision", "BoomChannelsText", "BoomStatusText",
        "BoomFIFOText", "BoomROBText", "BoomMemorySource", "BoomInboundText",
        "BoomReadSV", "BoomMore", "BoomWriters",
    ), ("BoomTile.sv",)),
    "BoomFabricSource": ("NativeResponses.sv",),
    "BoomBus": ("NativeMemory.sv",),
    "BoomManager": ("NativeFabric.sv",),
    "BoomDevices": ("NativeDevices.sv", "NativePlatform.sv"),
}


def binding(obj, edges):
    source = obj.with_suffix(".lean")
    record = dict(schema=1, source=digest(source), public=digest(obj), dependencies=digest(edges))
    for name in SOURCE_INPUTS.get(obj.stem, ()):
        for side in ("hw", "firrtl"):
            path = obj.parent / f"{side}.{name}"
            if path.stat().st_mtime_ns > obj.stat().st_mtime_ns:
                raise ValueError(f"stale Lean input {path}")
            record[path.name] = digest(path)
    if obj.stem in ("BoomFabric", "BoomFabricData"):
        for name in re.findall(r'include_str "([a-z.]+)"', source.read_text()):
            path = source.parent / name
            if path.stat().st_mtime_ns > obj.stat().st_mtime_ns:
                raise ValueError(f"stale Lean input {path}")
            record[name] = digest(path)
    return record


def captured(obj):
    edges = obj.parent / "axiom-edges" / (obj.stem + ".jsonl")
    stamp = edges.with_suffix(".json")
    if not stamp.is_file() or not edges.is_file() or json.loads(stamp.read_text()) != binding(obj, edges):
        raise ValueError(
            f"missing or stale dependency data for {obj}. "
            "Rebuild with FC_BOOM_AXIOMS=1 make verify-boom-reset-trace"
        )
    return edges
