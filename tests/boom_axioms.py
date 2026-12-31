"""Audit the transitive Lean axioms of the independent BOOM trace theorems."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cold/chipyard"))
from boom_axiom_graph import SDK, SOURCE, Reader, binding, captured, command, digest

TILE_ROOTS = [
    "BoomFullTrace." + n for n in ("hwImport", "firrtlImport", "independentSRAM", "qualifiedSRAM")
]
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def display(name):
    return ".".join(map(str, reversed(name)))


def reviewed(module, name, refs):
    """Recognize the private certificate checks emitted by the pinned Lean SDK.

    Check the dependencies of the *type*, including both certificate
    arguments, as well as the compiler-generated name. Report these axioms
    explicitly. They rely on native execution and are not kernel reductions.
    """
    if len(name) < 7 or name[-3:] != [0, module, "_private"] or name[0] != "ax_1" or name[2] != "_native":
        raise ValueError("unexpected axiom " + display(name))
    if name[1] == "bv_decide" and refs == [
        ["Eq"],
        ["Bool"],
        ["verifyBVExpr", "Reflect", "BVDecide", "Tactic", "Std"],
        ["_expr_def_1", *name[3:]],
        ["_cert_def_1", *name[3:]],
        ["true", "Bool"],
    ]:
        return "bv_decide"
    if name[1] == "native_decide":
        pair_tables = {"BoomSRAM": ("hw", "firrtl"), "BoomFabric": ("shared",)}
        for side in pair_tables.get(module, ()):
            if name[3:-3] == [side + "Bytes", module] and refs == [
                ["Eq"],
                ["Bool"],
                ["decide", "Decidable"],
                ["all", "List"],
                ["Pair", "BoomSRAM"],
                [side, module],
                ["check", "Pair", "BoomSRAM"],
                ["true", "Bool"],
                ["instDecidableEqBool"],
            ]:
                return "native_decide"
        if (
            module == "BoomFabric"
            and name[3:-3] == ["checked", module]
            and refs
            == [
                ["Eq"],
                ["Bool"],
                ["decide", "Decidable"],
                ["check", module],
                ["true", "Bool"],
                ["instDecidableEqBool"],
            ]
        ):
            return "native_decide"
    raise ValueError("unreviewed native axiom " + display(name))


def audit(reader, objects, roots):
    graphs, axioms, bindings = [], {}, {}
    for obj in objects:
        if obj.stat().st_mtime_ns < obj.with_suffix(".lean").stat().st_mtime_ns:
            raise ValueError("stale Lean object " + str(obj))
        path = reader.extract(obj) if obj.with_suffix(".olean.private").exists() else captured(obj)
        graphs.append(path)
        if obj.stem in bindings:
            raise ValueError("duplicate module " + obj.stem)
        bindings[obj.stem] = binding(obj, path)
        with path.open() as stream:
            for name, (kind, refs) in map(json.loads, stream):
                if kind == "axiom":
                    axioms[tuple(name)] = (obj.stem, refs)
    reports = reader.traverse(graphs, roots)
    used = {}
    for result in reports:
        if set(result["sdk_axioms"]) - STANDARD:
            raise ValueError("unreviewed SDK axioms " + str(result["sdk_axioms"]))
        local = {}
        for name in result["local_axioms"]:
            module, refs = axioms[tuple(name)]
            local[display(name)] = reviewed(module, name, refs)
        if len(local) != len(result["local_axioms"]):
            raise ValueError("ambiguous local axiom name")
        used.update(local)
        result["native_checks"] = dict(Counter(local.values()))
        result["local_axioms"] = sorted(local)
        result["modules"] = len(result["modules"])
    names = sorted(used)
    indices = {n: i for i, n in enumerate(names)}
    for result in reports:
        result["local_axiom_indices"] = [indices[n] for n in result.pop("local_axioms")]
    return {
        "lean": command(SDK / "bin/lean", "--version", text=True, capture_output=True).stdout.strip(),
        "auditor_sha256": digest(SOURCE),
        "objects": len(bindings),
        "bindings_sha256": hashlib.sha256(json.dumps(bindings, sort_keys=True).encode()).hexdigest(),
        "local_axioms": names,
        "theorems": reports,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tile", type=Path, default=ROOT / "build/native-hw/command")
    parser.add_argument("--soc", type=Path, help="additional directory containing the SoC proof")
    parser.add_argument("--theorem", action="append", default=[], help="extra theorem to audit")
    parser.add_argument("--out", type=Path, help="defaults to BoomAxioms.json in the proof directory")
    args = parser.parse_args()
    roots = TILE_ROOTS.copy()
    objects = sorted(args.tile.glob("*.olean"))
    if args.soc:
        roots.extend(
            ["BoomFabric.checked", "BoomFabric.sharedBytes", "BoomSoC.independent64", "BoomSoC.qualified64"]
        )
        for name in ("RTLReplay", "RTLReset", "FabricReset", "BoomFabric", "BoomSoC"):
            objects.append(args.soc / (name + ".olean"))
    report = args.out or (args.soc or args.tile) / "BoomAxioms.json"
    report.unlink(missing_ok=True)
    with TemporaryDirectory() as tmp:
        result = audit(Reader(Path(tmp)), objects, roots + args.theorem)
    report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for item in result["theorems"]:
        print(
            "PASS", item["theorem"], item["modules"], "modules", item["sdk_axioms"], item["native_checks"]
        )
    print("Full axiom names and theorem index sets in", report)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stderr:
            raise SystemExit(exc.stderr) from exc
        raise
