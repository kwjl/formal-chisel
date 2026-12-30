"""Close the feedback relation of the complete observable BoomTile.

The earlier depth-four interface is a regression target. The full proof
continues to the fixed point of both imported sequential dependency graphs.
No unpaired field can become an arbitrary operand of this transition.
"""

from concurrent.futures import ThreadPoolExecutor
import json
import os

import boom_upstream as up


def feedback(native, ref):
    """Compute exact transitive register fan-in on both exports."""
    todo = {name for name, _ in ref.signature["outputs"]}
    visited = set(todo)
    state = set()
    while todo:
        fresh = set()
        for t in (native, ref):
            _, _, pins = t.cone(sorted(todo))
            fresh.update(n for k, n, _ in pins.values() if k == "state")
        todo = fresh - visited
        unpaired = (todo - native.results.keys()) | (todo - ref.results.keys())
        if unpaired:
            raise ValueError(f"unmatched feedback in full BOOM trace: {min(unpaired)}")
        visited.update(todo)
        state.update(todo)
    return state


def _prepare(native, ref, mapping, fields, digests):
    import boom_tail_bpd
    import boom_tail_cache
    import boom_tail_core
    import boom_tail_fetch

    groups = {k: [] for k in (boom_tail_core, boom_tail_cache, boom_tail_fetch, boom_tail_bpd)}
    for n in fields:
        if n.startswith("core."):
            module = boom_tail_core
        elif n.startswith("frontend.bpd."):
            module = boom_tail_bpd
        elif n.startswith("frontend."):
            module = boom_tail_fetch
        else:
            module = boom_tail_cache
        groups[module].append(n)
    return [bank for module, names in groups.items() if names
            for bank in module._prepare(native, ref, mapping, names, digests)]


def assemble(native, ref, mapping, layout, support, modules, deep, last, digests, previous):
    checked = [name for bank, _ in layout for name in bank]
    checked.extend(n for _, fields, _, _ in modules + deep + last for n in fields)
    state = feedback(native, ref)
    if len(checked) != len(set(checked)) or not state.issuperset(checked):
        raise ValueError("overlapping or unreachable BOOM feedback state")
    remaining = state - set(checked)
    tail = _prepare(native, ref, mapping, remaining, digests)
    added = [n for _, fields, _, _ in tail for n in fields]
    if len(added) != len(remaining) or set(added) != remaining:
        raise ValueError("missing, duplicate or unexpected BOOM feedback register")
    shards = {}
    code, frontier = up._composition(native, ref, mapping, layout, support, modules, deep,
                                     last + tail, digests, previous, shards=shards)
    if frontier:
        raise ValueError("incomplete fixed point")
    report = {"digests": digests, "outputs": ref.signature["outputs"],
              "initial_fields": checked, "tail_updates": {n: f for n, f, _, _ in tail},
              "closed_fields": len(state), "open_reads": frontier, "wiring": list(shards)}
    return tail, shards, code, report


def check_wiring(out, lean, shards, code, report, *, reserved=0):
    lean(out, "BoomWiring.lean", shards["BoomWiring"], module=True)
    names = [k for k in shards if k != "BoomWiring"]
    workers = min(4, max(1, int(os.getenv("FC_LEAN_JOBS", "4")) - reserved))
    def check(name):
        lean(out, name + ".lean", shards[name], module=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(check, names))
    lean(out, "BoomFullTrace.lean", code, module=True, export=False)
    (out / "BoomFullTrace.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS closed BOOM trace: {len(report['outputs'])} outputs, "
          f"{report['closed_fields']} state fields, no open reads", flush=True)
