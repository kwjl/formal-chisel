"""Full observable trace from independent power-up on the deterministic BOOM pair."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile

from boom_power_boot import DIGESTS, ROOT, exports
from native_hw import hw_equiv, lean
import boom_equiv
import state_layout


def prove(native, reference, out):
    out.mkdir(parents=True, exist_ok=True)
    audit = out / "BoomFullTrace.json"
    audit.unlink(missing_ok=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(hw_equiv._translate, folder, "BoomTile", name, layout=True)
                for folder, name in ((native, "hw"), (reference, "firrtl"))]
        (a, hw, left), (b, firrtl, right) = [job.result() for job in jobs]
    if {"hw": left, "firrtl": right} != DIGESTS:
        raise ValueError("unexpected deterministic BOOM pair")
    mapping = state_layout.plan(a, b)
    lean(out, "StateLayout.lean", state_layout.proof(mapping, DIGESTS), module=True, export=False)
    boom_equiv.prove_outputs(a, hw, b, firrtl, DIGESTS, out, lean, deterministic=True)
    print("PASS independentPowerUp for all reset-starting finite traces", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", type=Path, default=ROOT / "build/native-hw/deterministic")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        prove(*exports(tmp), args.proofs)
