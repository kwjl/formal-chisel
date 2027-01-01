"""Qualify the private register drivers and ordered memory plans from the two exports."""

import os
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from fabric_certificate import pages
from private_certificate import parse

PARTS = 8


def layout(raw, feedback):
    """Emit a row-width table. The kernel builds the actual commands and checks both branches."""
    sig, code, ids = parse(raw, True)
    start = len(sig["inputs"])
    count = len(sig["state"])
    widths = [0] * count
    initial = sig["inputs"] + sig["state"]
    base = start + count
    writes = set()
    live_writes = set()
    scalar = Counter()
    live = 0
    for j, (name, size) in enumerate(sig["state"]):
        target = ids[len(sig["outputs"]) + j]
        if not name.endswith(".Memory"):
            if 0 <= target < start:
                scalar["input"] += 1
                continue
            if not base <= target < base + len(code):
                raise ValueError("unexpected scalar driver index")
            kind = {1: "mask", 11: "mux", 10: "concat"}.get(code[target - base][0])
            if not kind:
                raise ValueError("unsupported scalar driver")
            scalar[kind] += 1
            continue
        seen = set()
        pending = [target]
        while pending:
            i = pending.pop()
            if i == start + j or i in seen:
                continue
            if not base <= i < base + len(code):
                raise ValueError("memory driver reads unrelated state")
            seen.add(i)
            k, w, a, b, c = code[i - base]
            if w != size:
                raise ValueError("memory width change")
            if k == 11:
                pending.extend((b, c))
            elif k == 22:
                if not 0 <= c < i:
                    raise ValueError("missing row data")
                row = code[c - base][1] if c >= base else initial[c][1]
                if not row or size % row or widths[j] not in (0, row):
                    raise ValueError("inconsistent SRAM row width")
                widths[j] = row
                writes.add(i)
                if name in feedback:
                    live_writes.add(i)
                pending.append(a)
            elif k or a:
                raise ValueError("unexpected SRAM driver")
        if not widths[j]:
            raise ValueError("no writes for SRAM")
        live += int(name in feedback)
    return widths, {
        "scalar_registers": sum(scalar.values()),
        "drivers": dict(scalar),
        "memories": count - sum(scalar.values()),
        "memory_writes": len(writes),
        "retained_memories": live,
        "retained_writes": len(live_writes),
    }


def sources(name, widths):
    header = f"""
namespace {name}
open CIRCTSSA.Private CIRCTSSA.Private.Next FabricReset.Cert
set_option maxHeartbeats 20000000
set_option maxRecDepth 180000
"""
    end = f"\nend {name}\n"
    data = f"import {name}Data\nimport CIRCTNext\n" + header
    data += f"def rows : Pages := {pages(widths, 19)}\n" + end
    rows = []

    def split(a, b):
        if b - a <= 128:
            lemma = f"drivers{a}"
            rows.append(f"theorem {lemma} : allAux (check tile rows) {a} {b - a} = true := by decide +kernel")
            return f"(slice {lemma})"
        mid = (a + b) // 2
        return f"(splice {split(a, mid)} {split(mid, b)})"

    proof = split(0, len(widths))
    imports = f"import {name}Ports\n"
    parts = {}
    for i in range(PARTS):
        module = f"{name}NextPart{i}"
        parts[module] = f"import {name}Rows\n" + header + "\n".join(rows[i::PARTS]) + end
        imports += f"import {module}\n"
    result = (
        imports
        + header
        + f"""
theorem drivers : Next.Checked tile rows :=
  {proof}

theorem nextState (s u : Values) (hs : s.size = tile.regs) (hu : u.size = tile.inputs.size) :
    edge tile rows s u = CIRCTSSA.run tile.graph s u := exact_edge drivers hs hu

theorem nextTrace (s : Values) (xs : List Values) (hs : s.size = tile.regs)
    (hu : ∀ u ∈ xs, u.size = tile.inputs.size) :
    trace (edge tile rows) s xs = trace (RTLReplay.step tile.program) s xs :=
  exact_trace drivers certified s xs hs hu
"""
        + end
    )
    return data, parts, result


def compile_next(compile_module, out, tile, name, raw, feedback):
    widths, stats = layout(raw, feedback)
    data, parts, result = sources(name, widths)
    compile_module(out, tile, name + "Rows", data)

    def run(item):
        compile_module(out, tile, *item)

    workers = max(1, min(PARTS, int(os.getenv("FC_LEAN_JOBS", "4"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(run, parts.items()))
    compile_module(out, tile, name + "Next", result)
    return dict(**stats, next_state=name + ".nextState", next_trace=name + ".nextTrace")
