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
from boom_gate import kernel_roots
import flat_graphs
import original_boom
import private_commands
import private_deep
import private_physical
import private_projected
import private_rows
from private_certificate import PARTS
from private_next import PARTS as NEXT_PARTS

TILE_ROOTS = [
    "BoomFullTrace." + n for n in ("hwImport", "firrtlImport", "independentSRAM", "qualifiedSRAM")
]
# This interface covers both current outputs and every successor bank, even
# if the full trace proof stops referencing one of its component lemmas.
OUTPUT_ROOTS = ["BoomOutputs.observe_equal", "BoomOutputs.after_one_edge"]
BANK_ROOTS = kernel_roots()
# These must remain independent of any native evaluator, including BV reflection.
WITNESSES = (private_deep, private_rows, private_commands, private_projected, private_physical)
KERNEL_ROOTS = [
    *flat_graphs.ROOTS,
    *original_boom.ROOTS,
    *(root for group in WITNESSES for root in group.ROOTS),
    "PrivateHW.allImages",
    "PrivateFIRRTL.allImages",
    "BoomSRAM.hwBytes",
    "BoomSRAM.firrtlBytes",
    "BoomFabric.sharedBytes",
    "BoomFabric.checked",
    "CIRCTSSA.compile",
    "BoomFabric.links",
    "BoomSoC.Wiring.checked",
    "CIRCTSSA.extractLive",
    "CIRCTSSA.Private.Design.certify",
    "PrivateHW.certified",
    "PrivateFIRRTL.certified",
    "PrivateHW.outputs",
    "PrivateFIRRTL.outputs",
    "PrivatePair.agree",
    "PrivateBridge.attachedHW",
    "PrivateBridge.attachedRef",
    "PrivateBridge.trace64",
    "PrivateBridge.lowered64",
    "CIRCTSSA.Private.Next.scalar",
    "CIRCTSSA.Private.Next.decoded",
    "CIRCTSSA.Private.Next.commits",
    "CIRCTSSA.Private.Next.exact_trace",
    *(f"{side}.{theorem}" for side in ("PrivateHW", "PrivateFIRRTL")
      for theorem in ("drivers", "nextState", "nextTrace")),
    *("CIRCTSSA.Memory." + rule for rule in (
        "inject_bit", "inject_row", "reverse", "patch_extract", "ordered", "advance",
        "checked", "ssaAdvance", "storeAll", "physical", "emitted", "applyPacket", "physicalPacket",
    )),
    *("CIRCTSSA.Feedback." + rule for rule in ("stableHW", "stableRef", "hw64", "firrtl64")),
    *(f"{side}.bank{i}" for side in ("PrivateHW", "PrivateFIRRTL") for i in range(8)),
    "PrivateHW.attached",
    "PrivateFIRRTL.attached",
    *(f"{side}.{lemma}{i}" for side in ("PrivateHW", "PrivateFIRRTL")
      for lemma in ("outgoing", "physicalQueue") for i in (2, 3, 4)),
    "CIRCTSSA.Immediate.agreement",
    "CIRCTSSA.Immediate.independent64",
    *("NativeRewrite." + rule for rule in (
        "nestedExtract", "signPad_eq", "resize_ok", "andFold", "laneMask", "staticLeft",
        "staticRight", "dynamicRight", "dynamicLeft", "doubleRepeat", "select", "index",
        "ssaIndex", "ssaExtract", "ssaConcat", "ssaSignPad", "ssaResize", "ssaLeft", "ssaUnsignedRight",
        "ssaSignedRight", "ssaDynamicRight", "ssaDynamicLeft", "ssaBitwise", "resize_value",
        "arithmetic", "comparison", "signedDivRem", "unsignedDivRem",
    )),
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
    raise ValueError("unreviewed native axiom " + display(name))


def audit(reader, objects, roots, *, require_kernel=False):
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
        if local and (require_kernel or result["theorem"] in OUTPUT_ROOTS + KERNEL_ROOTS + BANK_ROOTS):
            raise ValueError(f"{result['theorem']} requires {len(local)} native evaluation axioms")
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
        "native_free": not used,
        "bindings_sha256": hashlib.sha256(json.dumps(bindings, sort_keys=True).encode()).hexdigest(),
        "local_axioms": names,
        "theorems": reports,
    }


def check_inputs(tile, soc):
    """Reject sidecars from a different export before auditing the checked objects."""
    report = json.loads((soc / "BoomSoC.json").read_bytes())
    for side in ("hw", "firrtl"):
        for ext, expected in (
            ("ssa", report["ssa_sha256"][side]),
            ("ops", report["program_sha256"]),
            ("json", report["controller_abi_sha256"]),
        ):
            file = soc / f"{side}.{ext}"
            if digest(file) != expected:
                raise ValueError(f"stale controller export {file}")
    private = {f"{side}.{ext}": digest(tile / f"{side}.{ext}")
               for side in ("hw", "firrtl") for ext in ("ssa", "ops")}
    if report["private_sha256"] != private:
        raise ValueError("stale private export")
    original = report.get("original_rtl", {})
    if (original.get("reader_sha256") != digest(original_boom.READER)
            or any(digest(soc / file) != report["rtl_sha256"][side][name]
                   for file in original_boom.FILES for side, name in [file.split(".", 1)])):
        raise ValueError("stale original RTL evidence")
    # CheckBoomSource uses include_str on this inventory. Bind its input
    # to the exact declarations in the module that proved the slot map.
    from build import module_source
    inventory = original_boom.READER.with_name("BoomPipeLink.lean")
    if (soc / inventory.name).read_text() != module_source(inventory.read_text(), compact=False):
        raise ValueError("stale registered read inventory")
    packed = report.get("packed_rtl", {})
    if (packed.get("reader_sha256") != digest(flat_graphs.READER)
            or packed.get("sha256") != {n: digest(soc / n) for n in flat_graphs.FILES}):
        raise ValueError("stale packed RTL evidence")
    sources = [tile / "BoomFullTrace.lean", *soc.glob("*.lean")]
    if report["proofs_sha256"] != {p.name: digest(p) for p in sources}:
        raise ValueError("stale SoC proof sources")


def compare_native(result, baseline):
    """Compare names per root. A reduction elsewhere cannot offset a new dependency."""
    def dependencies(report):
        names = report["local_axioms"]
        return {
            row["theorem"]: {names[i] for i in row["local_axiom_indices"]}
            for row in report["theorems"]
        }

    before, after = dependencies(baseline), dependencies(result)
    for theorem, allowed in before.items():
        if theorem not in after:
            raise ValueError("missing audit root " + theorem)
        added = after[theorem] - allowed
        if added:
            raise ValueError(f"{theorem} gained native dependencies {sorted(added)}")
    added = set(result["local_axioms"]) - set(baseline["local_axioms"])
    if added:
        raise ValueError(f"new native dependencies {sorted(added)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tile", type=Path, default=ROOT / "build/native-hw/command")
    parser.add_argument("--soc", type=Path, help="additional directory containing the SoC proof")
    parser.add_argument("--theorem", action="append", default=[], help="extra theorem to audit")
    parser.add_argument("--baseline", type=Path, help="reject new native dependencies per theorem")
    parser.add_argument("--out", type=Path, help="defaults to BoomAxioms.json in the proof directory")
    parser.add_argument(
        "--require-kernel",
        action="store_true",
        help="reject all native evaluation axioms including BV certificate checks",
    )
    args = parser.parse_args()
    objects = sorted(args.tile.glob("*.olean"))
    # Audit even a bank the composition no longer references. Require all
    # expected gate proofs and let the baseline pin every individual name.
    banks = {obj.stem + ".equal" for obj in objects if obj.stem.startswith("BoomReadBank")}
    if len(banks) != 180 or not banks.issuperset(BANK_ROOTS):
        raise ValueError("incomplete bank set for the 64-hart BOOM audit")
    roots = TILE_ROOTS + OUTPUT_ROOTS + sorted(banks)
    if args.soc:
        roots.extend([*KERNEL_ROOTS, "BoomSoC.independent64", "BoomSoC.qualified64", "BoomSoC.sourceIndependent64"])
        for name in (
            "RTLReplay",
            "RTLReset",
            "FabricReset",
            "CIRCTSSA",
            "CIRCTBinding",
            "BoomFabricData",
            *(f"BoomFabricPart{i}" for i in range(8)),
            "BoomFabric",
            "BoomSoC",
            "NativeRewrite",
            "CIRCTSlice",
            "CIRCTPrivate",
            "CIRCTTrace",
            "CIRCTPorts",
            *(name + suffix for name in ("PrivateHW", "PrivateFIRRTL")
              for suffix in ("Data", *(f"Part{i}" for i in range(PARTS)), "", "Ports")),
            "PrivatePair",
            "PrivateBridge",
            "CIRCTMemory",
            "CIRCTNext",
            "CIRCTStore",
            *(name + suffix for name in ("PrivateHW", "PrivateFIRRTL")
              for suffix in ("Rows", *(f"NextPart{i}" for i in range(NEXT_PARTS)), "Next")),
            "CIRCTFeedback",
            "CIRCTBank",
            "CIRCTQueue",
            *(name + suffix for name in ("PrivateHW", "PrivateFIRRTL")
              for suffix in ("Buffers", "CSR", "Registers", "Attach")),
            "CIRCTImmediate",
            "CIRCTQueueLink",
            "CIRCTOutbound",
            *(module for group in WITNESSES for module in group.MODULES),
            *flat_graphs.MODULES,
            *original_boom.MODULES,
        ):
            objects.append(args.soc / (name + ".olean"))
    report = args.out or (args.soc or args.tile) / "BoomAxioms.json"
    if args.require_kernel and args.out is None:
        report = report.with_name("BoomKernelAudit.json")
    if args.baseline and report.resolve() == args.baseline.resolve():
        parser.error("baseline and output must be different files")
    report.unlink(missing_ok=True)
    if args.soc:
        check_inputs(args.tile, args.soc)
    with TemporaryDirectory() as tmp:
        result = audit(Reader(Path(tmp)), objects, roots + args.theorem, require_kernel=args.require_kernel)
    if args.baseline:
        compare_native(result, json.loads(args.baseline.read_bytes()))
    report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for item in result["theorems"]:
        print(
            "PASS", item["theorem"], item["modules"], "modules", item["sdk_axioms"], item["native_checks"]
        )
    print("Full axiom names and theorem index sets in", report)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    except subprocess.CalledProcessError as exc:
        if exc.stderr:
            raise SystemExit(exc.stderr) from exc
        raise
