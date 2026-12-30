"""Check BOOM packed RAM projections from complete split tile exports."""

import argparse
import copy
from pathlib import Path

from native_hw import hw_equiv, lean

import state_layout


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
    import closed_trace
    import bounded_trace
    models = check_layout(native, reference, out)
    if boom_equiv.prove_register_boundary(*models, out, lean):
        raise AssertionError("unrestricted update mismatch at BOOM register boundary")
    boom_equiv.prove_initialization(*models, out, lean)
    boom_trace.prove_boundary(*models, out, lean)
    closed_trace.prove_closed(*models, out, lean)
    bounded_trace.prove_tilelink(*models, out, lean)
    boom_equiv.prove_outputs(*models, out, lean)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--proofs", type=Path, required=True)
    args = parser.parse_args()
    compare_layout(args.native, args.reference, args.proofs)
