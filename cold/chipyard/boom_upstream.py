"""Discharge the state reads behind every immediate BoomTile output register.

Grouping only determines SAT problem sizes. Operands are the actual
transition inputs and mapped state, with no guessed constants. The joint
step feeds all three layers back to their consumers on every subsequent edge.
"""

from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re

import boom_frontier
from boom_equiv import miter

_ROOT = Path(__file__).resolve().parents[2]


def _group(name):
    """Keep updates sharing an expensive combinational cone together."""
    if name.startswith(("buffer", "tlMaster")):
        return "buffer"
    if name.startswith("dcache.mshrs."):
        return "mshr"
    if name.startswith("core.rob."):
        for flag in ("exception", "bsy"):
            if "rob_" + flag in name:
                return flag
        return "control"
    if name.startswith("core.csr."):
        return "csr"
    if name.startswith("core.rename_stage.r_uop"):
        return "rename"
    if name.startswith("core.") and "freelist" in name:
        return "free"
    if name.startswith("core.") and ("iss" in name or "rename" in name):
        return "issue"
    return name.split(".")[0]


def _sources(layout):
    assigned = {n for names, _ in layout for n in names}
    return {n for _, pins in layout for k, n, _ in pins if k == "state"} - assigned


def _prepare(native, ref, mapping, names, digests):
    groups = defaultdict(list)
    for n in sorted(names):
        groups[_group(n)].append(n)
    widths = dict(ref.signature["state"])
    for name in names:
        if name not in widths or name in mapping["memories"]:
            raise ValueError(f"cannot feed an unmatched or repacked register back as {name}")
    modules = []
    for i, fields in enumerate(groups.values()):
        body, pins = miter(native, ref, mapping, fields, state=True, large=True)
        name = f"BoomReadBank{i}"
        code = f"""import Std.Tactic.BVDecide
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
namespace {name}
set_option maxRecDepth 180000
set_option maxHeartbeats 32000000
{body}
end {name}
"""
        modules.append((name, fields, pins, code))
    return modules


def _check(modules, out, lean):
    def verify(m):
        name, fields, _, code = m
        lean(out, name + ".lean", code, module=True)
        print(f"PASS {name} updates for {len(fields)} upstream reads", flush=True)

    # The largest cones can exceed 1 GiB per Lean process. The combined
    # theorem imports only freshly compiled banks, after all have passed.
    def priority(m):
        name, fields, _, code = m
        execute = name.startswith("BoomReadBankFront") and boom_frontier._group(fields[0]) == "Execute"
        return not execute, -len(code)

    workers = max(1, min(4, int(os.getenv("FC_LEAN_JOBS", "4"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(verify, sorted(modules, key=priority)))


def _coordinates(layout, widths, value):
    """Invert exactly the product and high-to-low concatenation in each miter."""
    coords, types = {}, []
    for i, (fields, _) in enumerate(layout):
        word = value + ".2" * i + (".1" if i + 1 < len(layout) else "")
        lo = 0
        for name in reversed(fields):
            if name in coords:
                raise ValueError(f"repeated feedback state {name}")
            w = widths[name]
            coords[name] = f"(BitVec.extractLsb' {lo} {w} {word})"
            lo += w
        types.append(f"BitVec {lo}")
    return coords, " × ".join(types)


def _product(calls, equality):
    if not equality:
        return "(" + ",\n    ".join(calls) + ")"
    result = calls[-1]
    for term in reversed(calls[:-1]):
        result = f"pairEq ({term}) ({result})"
    return result


def _restore(name, layout):
    """Restore arbitrary ignored bits. Check both projection laws in Lean."""
    from state_layout import project
    rows, wide, narrow = layout["rows"], layout["native"], layout["reference"]
    # Merge contiguous slices only when both source and destination
    # offsets advance together. Many adjacent fields share one run.
    runs = []
    for src, dst, length in sorted(layout["fields"]):
        if runs and (src, dst) == (runs[-1][0] + runs[-1][2], runs[-1][1] + runs[-1][2]):
            runs[-1][2] += length
        else:
            runs.append([src, dst, length])
    parts = []
    for row in range(rows):
        lo = 0
        for src, dst, length in runs:
            if src > lo:
                parts.append(f"(BitVec.extractLsb' {row * wide + lo} {src - lo} pad)")
            parts.append(f"(BitVec.extractLsb' {row * narrow + dst} {length} y)")
            lo = src + length
        if lo < wide:
            parts.append(f"(BitVec.extractLsb' {row * wide + lo} {wide - lo} pad)")
    return f"""
namespace {name}
abbrev Wide := BitVec {wide * rows}
abbrev Narrow := BitVec {narrow * rows}
def project (x : Wide) : Narrow := {project(layout, "x")}
def restore (y : Narrow) (pad : Wide) : Wide :=
  {" ++ ".join(reversed(parts))}

theorem retained (y : Narrow) (pad : Wide) : project (restore y pad) = y := by
  dsimp only [project, restore]
  bv_decide

theorem complete (x : Wide) : restore (project x) x = x := by
  dsimp only [project, restore]
  bv_decide
end {name}
"""


def _retired(prior, signature):
    """Recheck the original, now absent CSR bank independently of the live logic."""
    removed = prior["removed"]
    if not removed:
        return ""
    if len(removed) != len(prior["updates"]) or len(dict(removed)) != len(removed):
        raise ValueError("incomplete retired CSR equations")
    reset = list(map(tuple, signature["inputs"])).index(("reset", 1))
    bits = sum(width for _, width in removed)
    body = "\n  ".join([*prior["lets"], " ++\n  ".join(prior["updates"])])
    return f"""
-- Former ordered native SV SHA256 {prior['former_hw_sha256']}
-- Former registers high to low {json.dumps(removed)}
abbrev Retired := BitVec {bits}
def resetPin (u : Valuation) : BitVec 1 := u 1 {reset}
def retiredStep (q : Retired) (rst : BitVec 1) : Retired :=
  {body}

""" + (_ROOT / "formal/BoomRetired.lean.in").read_text()


def _composition(native, ref, mapping, layout, support, modules, deep, digests, previous):
    widths = dict(ref.signature["state"])
    inputs = {path: i for i, (path, _) in enumerate(native.signature["inputs"])}
    sources = [(fields, pins) for _, fields, pins, _ in modules]
    outer = [(fields, pins) for _, fields, pins, _ in deep]
    first, _ = _coordinates(layout, widths, "q.1")
    second, ty = _coordinates(sources, widths, "q.2")
    third, far = _coordinates(outer, widths, "z.1")
    if second.keys() != _sources(layout) or third.keys() != _sources(layout + sources):
        raise ValueError("incomplete upstream feedback")
    external, pad, restore = {}, {}, []

    def args(pins, level):
        wires = []
        for kind, path, bits in pins:
            if kind == "inputs":
                term = f"(u {bits} {inputs[path]})"
            elif path in first and bits == widths[path]:
                term = first[path]
                if level == 0:
                    term = term.replace(" q.1", " q")
            elif level >= 1 and path in second and bits == widths[path]:
                term = second[path]
            elif level >= 2 and path in third:
                term = third[path]
                if bits != widths[path]:
                    if path not in pad:
                        index = len(pad)
                        pad[path] = index
                        restore.append(_restore(f"Ram{index}", mapping["memories"][path]))
                    j = pad[path]
                    term = f"(Ram{j}.restore {term} (z.2 {bits} {j}))"
            elif level == 3 and path not in first and path not in second:
                index = external.setdefault((path, bits), len(external))
                term = f"(x {bits} {index})"
            else:
                raise ValueError(f"unmapped observer or register input {path}")
            wires.append(" " + term)
        return "".join(wires)

    calls = [("BoomOutputs", args(support, 0))]
    banks = [(f"BoomOutputs.Bank{i}", args(pins, 1)) for i, (_, pins) in enumerate(layout)]
    producers = [(name, args(pins, 2)) for name, _, pins, _ in modules]
    final = [(name, args(pins, 3)) for name, _, pins, _ in deep]
    imports = "".join(f"import {name}\n" for name, _ in producers + final)
    frontier = [[name, w] for name, w in external]
    code = [f"""import BoomOutputs
{imports}
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- External input order {json.dumps(native.signature['inputs'])}
-- Padding order {json.dumps(list(pad))}
-- Open state reads per edge {json.dumps(frontier)}
namespace BoomReadTrace
open BoomOutputs
set_option maxRecDepth 90000
set_option maxHeartbeats 72000000
abbrev Sources := {ty}
abbrev Registers := BankState × Sources
abbrev Far := {far}
abbrev Back := Far × Valuation
""", *restore]
    layers = [("observe", calls, "Observation"), ("update", banks, "BankState"),
              ("supply", producers, "Sources"), ("advance", final, "Far")]
    for i, (label, terms, result) in enumerate(layers):
        variables = ["q", "u", "z", "x"][:max(2, i + 1)]
        call = " ".join(variables)
        used = set(re.findall(r"\b[quzx]\b", "".join(a for _, a in terms)))
        types = {"q": "BankState" if i == 0 else "Registers", "z": "Back"}
        for suffix, method in (("HW", "hw"), ("Ref", "firrtl"), ("Eq", "equal")):
            eq = suffix == "Eq"
            binders = " ".join(
                f"({'_' if not eq and v not in used else ''}{v} : {types.get(v, 'Valuation')})"
                for v in variables)
            body = _product([f"{n}.{method}{a}" for n, a in terms], eq)
            if eq:
                code.append(f"theorem {label}Eq {binders} : {label}HW {call} = {label}Ref {call} :=\n  {body}\n")
            else:
                code.append(f"noncomputable def {label}{suffix} {binders} : {result} :=\n  {body}\n")
    code.append((_ROOT / "formal/BoomReadTrace.lean.in").read_text())
    code.append(_retired(previous, native.signature))
    code.append("end BoomReadTrace\n")
    return "\n".join(code), frontier


def _reachability(native, ref, layers, frontier):
    """Check the partition against sequential fan-in on *both* imports.

    Count syntactic support only. This is independent of bank grouping and
    does not assume that a state difference will be externally observable.
    """
    todo = {n for n, _ in ref.signature["outputs"]}
    visited = set()
    counts = []
    native_only = []
    expected = [*layers, {n for n, _ in frontier}]
    while todo:
        visited.update(todo)
        reads = set()
        for t in (native, ref):
            roots = sorted(todo & t.results.keys())
            _, _, pins = t.cone(roots)
            reads.update(n for k, n, _ in pins.values() if k == "state")
        todo = reads - visited
        if len(counts) < len(expected) and todo != expected[len(counts)]:
            raise ValueError(f"wrong BOOM sequential support at depth {len(counts) + 1}")
        if todo:
            extra = sorted(todo - ref.results.keys())
            native_only.extend(extra)
            counts.append({"fields": len(todo), "native_only": len(extra)})
    if len(counts) < len(layers):
        raise ValueError("missing state in BOOM read proof")
    return {"depths": counts, "native_only": native_only}


def _audit(native, ref, fields):
    """Compare the exact original read interface, including all retired fields."""
    record = _ROOT / "formal/BoomUpstream.json"
    prior = json.loads(record.read_text())
    widths = dict(native.signature["state"])
    removed = prior["removed"]
    if any(n in native.results or n in ref.results for n, _ in removed):
        raise ValueError("an eliminated CSR field remains in a tile")
    joined = sorted([(n, widths[n]) for n in fields] + list(map(tuple, removed)))
    digest = hashlib.sha256(json.dumps(joined, separators=(",", ":")).encode()).hexdigest()
    if len(joined) != prior["count"] or digest != prior["sha256"]:
        raise ValueError("upstream names or widths changed")
    return prior


def prove(native, ref, mapping, layout, support, digests, out, lean):
    fields = _sources(layout)
    previous = _audit(native, ref, fields)
    modules = _prepare(native, ref, mapping, fields, digests)
    next_fields = _sources(layout + [(fields, pins) for _, fields, pins, _ in modules])
    deep = boom_frontier._prepare(native, ref, mapping, next_fields, digests)
    code, frontier = _composition(native, ref, mapping, layout, support, modules, deep, digests, previous)
    first = {n for bank, _ in layout for n in bank}
    closure = _reachability(native, ref, [first, fields, next_fields], frontier)
    _check(modules + deep, out, lean)
    lean(out, "BoomReadTrace.lean", code, module=True, export=False)
    report = {"digests": digests, "baseline": previous,
              "updates": {n: fields for n, fields, _, _ in modules},
              "next_updates": {n: fields for n, fields, _, _ in deep},
              "open_reads": frontier, "sequential_support": closure}
    (out / "BoomReadTrace.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS {len(fields)} upstream updates, {len(previous['removed'])} eliminated reads, "
          f"{len(next_fields)} further updates, {len(frontier)} deeper reads still open", flush=True)
