"""Discharge the state reads behind every immediate BoomTile output register.

Grouping only determines SAT problem sizes. Operands are the actual
transition inputs and mapped state, with no guessed constants. The joint
step feeds all four layers back to their consumers on every subsequent edge.
"""

from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import boom_deep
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


def _check(modules, out, lean, *, followup=None):
    def check_bank(m):
        name, fields, _, code = m
        lean(out, name + ".lean", code, module=True)
        if reader is not None:
            reader.extract(out / (name + ".olean"))
        # The consumer imports only the public proofs and noncomputable
        # definitions in the .olean files. Lean
        # 4.29 also writes private tactic data and interpreter IR, sometimes
        # hundreds of MiB per bank. Release that unused scratch immediately.
        for suffix in (".olean.private", ".olean.server", ".ir"):
            (out / (name + suffix)).unlink(missing_ok=True)
        print(f"PASS {name} updates for {len(fields)} upstream reads", flush=True)

    def verify(m):
        check_bank(m)
        # Reset convergence imports only this bank. Start it immediately
        # so a wide memory lemma need not wait for unrelated SAT jobs.
        if followup:
            check_bank(followup(m))

    # The largest cones can exceed 1 GiB per Lean process. The combined
    # theorem imports only freshly compiled banks, after all have passed.
    def priority(m):
        name, fields, _, code = m
        execute = ((name.startswith("BoomReadBankFront") and
                    boom_frontier._group(fields[0]) == "Execute")
                   or (name.startswith("BoomReadBankDeep") and
                       boom_deep._group(fields[0]) == "Ex"))
        return not execute, -len(code)

    # Some joint refutations exceed 10 GiB during checking or serialization.
    # Share the ordinary worker budget but bound concurrent large proofs.
    # A waiting gate job must not occupy a slot needed by smaller checks.
    large, small = deque(), []
    for m in sorted(modules, key=priority):
        heavy = m[0] == "BoomReadBankDeep25" or any(
            tactic in m[-1] for tactic in ("gate_resolve", "gate_reuse", "gate_support"))
        (large if heavy else small).append(m)

    def drain():
        while True:
            try:
                item = large.popleft()
            except IndexError:
                return
            verify(item)

    workers = max(1, min(8, int(os.getenv("FC_LEAN_JOBS", "4"))))
    gate_workers = max(1, min(workers, int(os.getenv("FC_BOOM_GATE_JOBS", "2"))))
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=workers) as pool:
        reader = None
        if os.getenv("FC_BOOM_AXIOMS") == "1":
            from boom_axiom_graph import Reader
            reader = Reader(Path(tmp))
        jobs = [pool.submit(drain) for _ in range(min(gate_workers, len(large)))]
        list(pool.map(verify, small))
        for job in jobs:
            job.result()


def _coordinates(layout, widths, value, balanced=False):
    """Invert exactly the product and high-to-low concatenation in each miter."""
    coords, types = {}, []
    def paths(root, size):
        if size == 1:
            return [root]
        mid = size // 2
        return paths(root + ".1", mid) + paths(root + ".2", size - mid)

    words = paths(value, len(layout)) if balanced else [
        value + ".2" * i + (".1" if i + 1 < len(layout) else "") for i in range(len(layout))]
    for (fields, _), word in zip(layout, words, strict=True):
        lo = 0
        for name in reversed(fields):
            if name in coords:
                raise ValueError(f"repeated feedback state {name}")
            w = widths[name]
            coords[name] = f"(BitVec.extractLsb' {lo} {w} {word})"
            lo += w
        types.append(f"BitVec {lo}")
    return coords, _tree(types, "({} × {})") if balanced else " × ".join(types)


def _tree(items, fmt):
    if not items:
        raise ValueError("empty bank tree")
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return fmt.format(_tree(items[:mid], fmt), _tree(items[mid:], fmt))


def _product(calls):
    result = calls[-1]
    for term in reversed(calls[:-1]):
        result = f"joinBanks ({term}) ({result})"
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


def _composition(native, ref, mapping, layout, support, modules, deep, last, digests, previous, *, shards=None):
    widths = dict(ref.signature["state"])
    inputs = {path: i for i, (path, _) in enumerate(native.signature["inputs"])}
    sources = [(fields, pins) for _, fields, pins, _ in modules]
    outer = [(fields, pins) for _, fields, pins, _ in deep]
    final_layout = [(fields, pins) for _, fields, pins, _ in last]
    first, _ = _coordinates(layout, widths, "q.1")
    second, ty = _coordinates(sources, widths, "q.2")
    third, far = _coordinates(outer, widths, "z.1")
    closed = shards is not None
    deterministic = previous.get("deterministic", False)
    if deterministic:
        import boom_reset_trace as reset
        if not closed or previous["removed"]:
            raise ValueError("independent reset requires a closed trace")
        pin = list(map(tuple, native.signature["inputs"])).index(("reset", 1))
    fourth, extra = _coordinates(final_layout, widths, "d", balanced=closed)
    if not fourth.keys() >= _sources(layout + sources + outer):
        raise ValueError("incomplete depth-four feedback")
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
            elif (level >= 2 and path in third) or (level >= 3 and path in fourth):
                term = third[path] if path in third else fourth[path]
                if bits != widths[path]:
                    if path not in pad:
                        index = len(pad)
                        pad[path] = index
                        restore.append(_restore(f"Ram{index}", mapping["memories"][path]))
                    j = pad[path]
                    term = f"(Ram{j}.restore {term} (z.2 {bits} {j}))"
            elif level == 4 and path not in first and path not in second:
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
    boundary = [(name, args(pins, 4)) for name, _, pins, _ in last]
    imports = "".join(f"import {name}\n" for name, _ in producers + final + boundary)
    frontier = [[name, w] for name, w in external]
    if closed and frontier:
        raise ValueError(f"unbound state in BOOM closed trace: {frontier[0]}")
    ns = "BoomFullTrace" if closed else "BoomReadTrace"
    header = f"-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}"
    code = [f"""import BoomOutputs
{"" if closed else imports}
-- SHA256 of each ordered SV input {json.dumps(digests, sort_keys=True)}
-- External input order {json.dumps(native.signature['inputs'])}
-- Padding order {json.dumps(list(pad))}
-- Open state reads per edge {json.dumps(frontier)}
namespace {ns}
open BoomOutputs
set_option maxRecDepth 90000
set_option maxHeartbeats 72000000
abbrev Sources := {ty}
abbrev Registers := BankState × Sources
abbrev Far := {far}
abbrev Back := Far × Valuation
abbrev Deep := {extra}

-- Each equal theorem specifies both original circuits. Inferring their
-- applications from the theorem lets Lean elaborate every pin list once.
structure Compared (α : Type) where
  hw : α
  ref : α
  agrees : hw = ref

def checked {{α : Type}} {{x y : α}} (h : x = y) : Compared α := ⟨x, y, h⟩

def joinBanks {{α β : Type}} (a : Compared α) (b : Compared β) : Compared (α × β) :=
  ⟨(a.hw, b.hw), (a.ref, b.ref), pairEq a.agrees b.agrees⟩
""", *restore]
    if closed:
        shards["BoomWiring"] = "\n".join(code) + f"\nend {ns}\n"
        # Export the large pin lists in independent public modules, keeping
        # linear binder elaboration and the kernel stack bounded per worker.
        # Every wire still mentions the bank's exact checked theorem.
        header_vars = [("q", "Registers"), ("u", "Valuation"), ("z", "Back"), ("d", "Deep")]
        pieces, bundle, size = [], [], 0
        def flush():
            name = f"BoomWiring{len(pieces)}"
            prefix = "Clear" if deterministic else ""
            deps = "".join(f"import {prefix}{k}\n" for k, _ in bundle)
            defs = "\n".join(t for _, t in bundle)
            shards[name] = f"""import BoomWiring
{deps}
{header}
namespace {ns}
open BoomOutputs
set_option maxRecDepth 90000
set_option maxHeartbeats 72000000
{defs}
end {ns}
"""
            pieces.append(name)
            bundle.clear()

        for j, (name, args_text) in enumerate(boundary):
            if size >= 320000:
                flush()
                size = 0
            used = set(re.findall(r"\b[quzd]\b", args_text))
            params = " ".join(f"({'' if k in used else '_'}{k} : {t})" for k, t in header_vars)
            bits = sum(widths[n] for n in last[j][1])
            definition = (f"noncomputable def wire{j} {params} : Compared (BitVec {bits}) :=\n"
                          f"  checked ({name}.equal{args_text})\n")
            if deterministic:
                definition += reset.wire(j, name, args_text, header_vars, pin)
            bundle.append((name, definition))
            size += len(args_text)
        if bundle:
            flush()
        required = ["BoomWiring", *pieces]
        if deterministic:
            required.append("ClearBoomOutputs")
        required.extend(("Clear" if deterministic else "") + n for n, _ in producers + final)
        code = ["".join(f"import {n}\n" for n in required) + f"""
{header}
-- Open state reads per edge []
namespace {ns}
open BoomOutputs
set_option maxRecDepth 90000
set_option maxHeartbeats 72000000
"""]
    layers = [("observe", calls, "Observation"), ("update", banks, "BankState"),
              ("supply", producers, "Sources"), ("advance", final, "Far"),
              ("feed", boundary, "Deep")]
    for i, (label, terms, result) in enumerate(layers):
        variables = ["q", "u", "z", "d", "x"][:max(2, i + 1)]
        call = " ".join(variables)
        used = set(re.findall(r"\b[quzdx]\b", "".join(a for _, a in terms)))
        types = {"q": "BankState" if i == 0 else "Registers", "z": "Back", "d": "Deep"}
        def binders(skip):
            return " ".join(
                f"({'_' if skip and v not in used else ''}{v} : {types.get(v, 'Valuation')})"
                for v in variables)
        if closed and i == 4:
            body = _tree([f"wire{j} q u z d" for j in range(len(boundary))],
                         "joinBanks ({}) ({})")
            used = set("quzd")
        else:
            body = _product([f"checked ({n}.equal{a})" for n, a in terms])
        code.append(f"""noncomputable def {label}Pair {binders(True)} : Compared {result} :=
  {body}
noncomputable def {label}HW {binders(False)} := ({label}Pair {call}).hw
noncomputable def {label}Ref {binders(False)} := ({label}Pair {call}).ref
theorem {label}Eq {binders(False)} : {label}HW {call} = {label}Ref {call} :=
  ({label}Pair {call}).agrees
""")
        if deterministic:
            code.append(reset.layer(i, label, terms, result, binders(False), call, pin,
                                    ref.signature["outputs"], layout))
    controller = "commands" in mapping
    common = (_ROOT / "formal/BoomStep.lean.in").read_text() + "\n"
    # In SRAM mode a step produces a frame of registers and commands.
    # Only the physical interpreter may feed these results back.
    if not controller:
        common += (_ROOT / "formal/BoomReadTrace.lean.in").read_text()
    code.append(common)
    code.append(_retired(previous, native.signature))
    if closed and not previous["removed"]:
        pin = list(map(tuple, native.signature["inputs"])).index(("reset", 1))
        code.append(f"def resetPin (u : Valuation) : BitVec 1 := u 1 {pin}\n")
    if deterministic:
        clear = (_ROOT / "formal/BoomClearStep.lean.in").read_text() + "\n"
    if controller:
        if not (closed and deterministic):
            raise ValueError("SRAM commands require the closed independent trace")
        from boom_sram_controller import wiring
        code.append(clear)
        code.append(wiring(mapping, widths, (layout, sources, outer, final_layout)))
        code.append((_ROOT / "formal/BoomSRAMTrace.lean.in").read_text())
    elif closed:
        code.append((_ROOT / "formal/BoomFullTrace.lean.in").read_text())
        if deterministic:
            code.append(clear + (_ROOT / "formal/BoomIndependent.lean.in").read_text())
        if "revision" in previous:
            # Only the pinned full tile has the 58-pin reset ABI. Bind
            # the proof to these very same bank applications, so Lean
            # checks the projections against the full step functions.
            import boom_power
            code.append(boom_power.generate(ref, layout, modules, banks, producers, len(last)))
    code.append(f"end {ns}\n")
    return "\n".join(code), frontier


def _reachability(native, ref, layers, frontier, additional=()):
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
        if len(counts) == 3:
            if set(additional) & (todo | visited):
                raise ValueError("redundant historical BOOM reads")
            todo.update(additional)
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


def check_deep_interface(native, fields, prior):
    widths = dict(native.signature["state"])
    ordered = sorted((name, widths[name]) for name in fields)
    digest = hashlib.sha256(json.dumps(ordered, separators=(",", ":")).encode()).hexdigest()
    if len(fields) != prior["count"] or digest != prior["sha256"]:
        raise ValueError("depth-four read set or widths changed from abfa808")


def prove(native, ref, mapping, layout, support, digests, out, lean, *, complete=False,
          deterministic=False):
    fields = _sources(layout)
    previous = ({"deterministic": True, "removed": []} if deterministic else
                _audit(native, ref, fields))
    modules = _prepare(native, ref, mapping, fields, digests)
    next_fields = _sources(layout + [(fields, pins) for _, fields, pins, _ in modules])
    deep = boom_frontier._prepare(native, ref, mapping, next_fields, digests)
    level4 = _sources(layout + [(names, pins) for _, names, pins, _ in modules + deep])
    additional = []
    if "revision" in previous:
        # Exact (path, native width) set in abfa808's open_reads report.
        historical = json.loads((_ROOT / "formal/BoomDeep.json").read_text())
        # A few former depth-four fields only occur further downstream
        # after constant propagation. Still check every historical field.
        additional = historical["additional"]
        level4.update(additional)
        check_deep_interface(native, level4, historical)
    last = boom_deep._prepare(native, ref, mapping, level4, digests)
    if deterministic:
        import boom_complete
        import boom_reset_trace as reset
        # The independent-state proof has a different fixed point than the
        # historical open-frontier regression. Check the exact new closure.
        tail, shards, full, audit = boom_complete.assemble(
            native, ref, mapping, layout, support, modules, deep, last, digests, previous)
        banks = modules + deep + last + tail
        import boom_gate
        if boom_gate.enabled(mapping, digests):
            banks = boom_gate.apply(banks)
        for helper in ("BoomNormalize", "BoomCacheNormalize", "BoomCoreNormalize"):
            if any(f"import {helper}\n" in code for _, _, _, code in banks):
                filename = helper + ".lean"
                lean(out, filename, (_ROOT / "formal" / filename).read_text(), module=True)
        reset.check_outputs(out, lean, layout, support, ref.signature["outputs"])
        _check(banks, out, lean, followup=reset.check_bank)
        if "commands" in mapping:
            audit.update(reset="independentSRAM", sram_import_assumptions={},
                         sram_instances=[key for key, _, _ in mapping["instances"]],
                         sram_write_lanes=sum(len(m.writes) for _, m, _ in mapping["commands"].values()))
        else:
            audit.update(reset="independentPowerUp")
        audit["reset_banks"] = len(banks) + len(layout)
        boom_complete.check_wiring(out, lean, shards, full, audit)
        return
    code, frontier = _composition(native, ref, mapping, layout, support, modules, deep, last,
                                  digests, previous)
    first = {n for bank, _ in layout for n in bank}
    closure = _reachability(native, ref, [first, fields, next_fields, level4], frontier, additional)
    if complete:
        import boom_complete
        tail, shards, full, audit = boom_complete.assemble(
            native, ref, mapping, layout, support, modules, deep, last, digests, previous)
    _check(modules + deep + last + (tail if complete else []), out, lean)
    # Both compositions depend on the banks, never on each other. Start
    # the intermediate proof while checking the full trace's pin lists.
    def check_prefix():
        lean(out, "BoomReadTrace.lean", code, module=True, export=False)

    if complete and int(os.getenv("FC_LEAN_JOBS", "4")) > 1:
        with ThreadPoolExecutor(max_workers=1) as pool:
            prefix = pool.submit(check_prefix)
            boom_complete.check_wiring(out, lean, shards, full, audit, reserved=1)
            prefix.result()
    else:
        check_prefix()
        if complete:
            boom_complete.check_wiring(out, lean, shards, full, audit)
    report = {"digests": digests, "baseline": previous,
              "updates": {n: fields for n, fields, _, _ in modules},
              "next_updates": {n: fields for n, fields, _, _ in deep},
              "additional": additional,
              "deep_updates": {n: fields for n, fields, _, _ in last},
              "open_reads": frontier, "sequential_support": closure}
    (out / "BoomReadTrace.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS {len(fields)} upstream updates, {len(previous['removed'])} eliminated reads, "
          f"{len(next_fields)} further updates, {len(level4)} depth-four updates, {len(frontier)} reads at next depth", flush=True)
