"""Check BOOM packed RAM projections from complete split tile exports."""

import argparse
import copy
import json
from pathlib import Path

from native_hw import hw_equiv, lean

import state_layout


def check_reset_coverage(out: Path, outputs, digests):
    """Require the same complete interface and RTL for all assembled results."""
    def header(name, prefix):
        with (out / (name + ".lean")).open() as stream:
            for row in stream:
                if row.startswith(prefix):
                    return json.loads(row[len(prefix):])
        raise AssertionError(f"{name} is missing {prefix}")

    covered = set()
    for name in ("BoomOutputs", "BoomClosedTrace", "BoomTileLink", "BoomResetEmpty", "BoomResetTime"):
        if header(name, "-- SHA256 of each ordered SV input ") != digests:
            raise AssertionError(f"different tile imports in {name}")
        if name.startswith("BoomReset"):
            if header(name, "-- Reset on successive sampled edges ") != [1, 0]:
                raise AssertionError(f"wrong reset schedule in {name}")
            covered.update(header(name, "-- Outputs "))
        else:
            fields = header(name, "-- Ordered results ")
            if name == "BoomOutputs":
                if fields != outputs:
                    raise AssertionError("incomplete initial or first-edge observation")
            else:
                covered.update(fields)
    if covered != set(outputs):
        raise AssertionError(f"reset coverage mismatch {covered ^ set(outputs)}")
    report = json.loads((out / "BoomReadTrace.json").read_text())
    if report["digests"] != digests:
        raise AssertionError("stale BOOM read report")
    baseline = json.loads((Path(__file__).resolve().parents[1] / "formal/BoomUpstream.json").read_text())
    if (report["baseline"] != baseline or
            header("BoomReadTrace", "-- Former registers high to low ") != baseline["removed"] or
            header("BoomReadTrace", "-- Open state reads per edge ") != report["open_reads"]):
        raise AssertionError("wrong historical or open BOOM read interface")
    full = json.loads((out / "BoomFullTrace.json").read_text())
    if (full["digests"] != digests or [n for n, _ in full["outputs"]] != outputs
            or full["open_reads"] or header("BoomFullTrace", "-- Open state reads per edge ")
            or header("BoomWiring", "-- Open state reads per edge ")):
        raise AssertionError("incomplete or stale BOOM trace proof")
    payload = header("BoomFullTrace", "-- Independently variable fields high to low ")
    if (header("BoomFullTrace", "-- Output ABI ") != full["outputs"]
            or sorted(payload) != sorted(n for n in outputs if "_bits_" in n)
            or sum(dict(full["outputs"])[n] for n in payload) != 370):
        raise AssertionError("wrong power-up observation interface")
    banks = (report["updates"] | report["next_updates"] | report["deep_updates"]
             | full["tail_updates"])
    for name in ("BoomResetState", "BoomIssueBoundary", "BoomReadTrace", "BoomFullTrace",
                 *full["wiring"], *banks):
        if header(name, "-- SHA256 of each ordered SV input ") != digests:
            raise AssertionError(f"different RTL in {name}")
    for name, fields in banks.items():
        if fields != header(name, "-- Ordered results "):
            raise AssertionError(f"bank layout mismatch in {name}")
    # Reconstruct the feedback set from the generated miter interfaces,
    # independently of the traversal that emitted the JSON partition.
    def entries(name, prefix):
        with (out / (name + ".lean")).open() as stream:
            for row in stream:
                if row.startswith(prefix):
                    yield json.loads(row[len(prefix):])

    direct = list(entries("BoomOutputs", "-- Ordered results "))[1:]
    reads = {n for name in ("BoomOutputs", *banks)
             for pins in entries(name, "-- Joint inputs and current state ")
             for kind, n, _ in pins if kind == "state"}
    first = [*direct, *report["updates"].values(), *report["next_updates"].values(),
             *report["deep_updates"].values()]
    initial = full["initial_fields"]
    rest = [n for fields in full["tail_updates"].values() for n in fields]
    if (initial != [n for fields in first for n in fields] or reads != set(initial + rest)
            or len(initial) != 8206 or len(initial) + len(rest) != full["closed_fields"]
            or len(set(initial + rest)) != full["closed_fields"]
            or not {n for n, _ in report["open_reads"]}.issubset(rest)):
        raise AssertionError("unaccounted BOOM feedback state")
    if header("BoomRobTrace", "-- Ordered SV input SHA256 ") != {
            "hw": digests["hw"], "reference": digests["firrtl"]}:
        raise AssertionError("ROB proof used a different tile")
    print(f"PASS all {len(covered)} outputs covered through reset and one active edge", flush=True)


def check_layout(native: Path, reference: Path, out: Path):
    out.mkdir(parents=True, exist_ok=True)
    a, hw, native_digest = hw_equiv._translate(native, "BoomTile", "hw", layout=True)
    b, firrtl, reference_digest = hw_equiv._translate(reference, "BoomTile", "firrtl", layout=True)
    if len(a["state"]) < 10000 or len(b["state"]) < 10000:
        raise AssertionError("expected two full BOOM tile translations")
    mapping = state_layout.plan(a, b)
    if not mapping["memories"]:
        raise AssertionError("expected packed memory differences in these two builds")
    digests = {"hw": native_digest, "firrtl": reference_digest}
    code = state_layout.proof(mapping, digests)
    lean(out, "StateLayout.lean", code, module=True, export=False)
    # Losing a single named field must prevent constructing this map.
    damaged = copy.deepcopy(a)
    victim = next(iter(mapping["memories"]))
    fields = damaged["layout"]["memories"][victim]["fields"]
    keys = {tuple(field[:2]) for field in b["layout"]["memories"][victim]["fields"]}
    del fields[next(i for i, f in enumerate(fields) if tuple(f[:2]) in keys)]
    try:
        state_layout.plan(damaged, b)
    except ValueError as err:
        if "missing field" not in str(err):
            raise
    else:
        raise AssertionError("unmatched array field escaped the projection check")
    print(f"PASS {len(mapping['memories'])} packed BOOM RAM projections, "
          f"{len(mapping['unused'])} unused reference binders", flush=True)
    return a, hw, b, firrtl, digests


def compare_layout(native: Path, reference: Path, out: Path):
    import boom_equiv
    import boom_trace
    import bounded_trace
    import closed_trace
    import reset_trace
    import rob_trace
    models = check_layout(native, reference, out)
    if boom_equiv.prove_register_boundary(*models, out, lean):
        raise AssertionError("unrestricted update mismatch at BOOM register boundary")
    boom_equiv.prove_initialization(*models, out, lean)
    boom_trace.prove_boundary(*models, out, lean)
    boom_trace.prove_reset_state(*models, out, lean)
    boom_trace.prove_issue_boundary(*models, out, lean)
    closed_trace.prove_closed(*models, out, lean)
    bounded_trace.prove_tilelink(*models, out, lean)
    boom_equiv.prove_outputs(*models, out, lean, complete=True)
    reset_trace.prove_reset(*models, out, lean)
    rob_trace.prove(native, reference, out, lean)
    check_reset_coverage(out, [name for name, _ in models[2]["outputs"]], models[4])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--proofs", type=Path, required=True)
    args = parser.parse_args()
    compare_layout(args.native, args.reference, args.proofs)
