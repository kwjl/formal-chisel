"""Check memory-bearing Large BOOM subtrees and stateful execution units.

Each pair starts with the same complete module from freshly elaborated
64-hart events. Match native files byte-for-byte against the full tile,
then reimport all SV including RAM implementations on both sides.
"""

import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path
from unittest.mock import patch

from native_sdq import compare_sdq
from native_boom_layout import compare_layout
from native_hw import Events, TOOLS, UPSTREAM, elaborate_tile, hw_equiv, independent, lean


# Number of live memory bits per instance. These checks ensure that replacing
# a stateful design by a stub on both paths cannot satisfy the test.
QUEUES = {f"Queue2_TLBundle{bus}_a32d128s4k4z4c": [2 * width]
          for bus, width in zip("ABCDE", (191, 190, 175, 147, 4), strict=True)}
BUFFERS = {
    "TLBuffer_a32d128s4k4z4c": [8, 294, 350, 380, 382],
    "TLBuffer_a32d128s3k4z4c": [8, 292, 348, 378, 380],
    "TLBuffer_a32d128s1k4z4u": [288, 376],
}
RAMS = {**QUEUES, **BUFFERS, "FullyPortedRF_3": [32], "BoomDuplicatedDataArray": [256 * 128] * 8}
SINGLETONS = ("Queue1_BranchPredictionBundle", "Queue1_BranchPredictionBundle_1")
UNITS = ("BoomProbeUnit", "BoomWritebackUnit", "PipelinedMultiplier", *SINGLETONS)


def compare(root, top, design, compiler, tile):
    root.mkdir()
    events = root / "input.fcb"
    events.write_bytes(independent(design, top, hierarchy=top in BUFFERS))
    for mode in ("release", "hw-graph"):
        folder = root / mode
        folder.mkdir()
        command = [compiler, events, mode]
        if mode == "hw-graph":
            command.extend(["--dump-hw", "--separate-always"])
        result = subprocess.run(command, cwd=folder, text=True, capture_output=True, check=False)
        if result.returncode:
            raise ValueError(f"{top} {mode}: {result.stderr[-1200:]}")
        if mode == "hw-graph":
            report = json.loads(result.stdout)
            assert report["backend"] == "hw" and not report["fallback"]
            if top in RAMS:
                assert "seq.firmem.read_port" in result.stderr and "seq.firmem.write_port" in result.stderr
            else:
                assert "seq.compreg" in result.stderr
                if top in SINGLETONS:
                    assert "seq.firmem" not in result.stderr
            assert "firrtl." not in result.stderr and "chirrtl." not in result.stderr
            # Compare every implementation file, including all children.
            for name in (folder / "filelist.f").read_text().splitlines():
                assert (tile / name).read_bytes() == (folder / name).read_bytes(), name

    hw_equiv.prove(root / "hw-graph", root / "release", top, root, lean)
    code = (root / "HWEquiv.lean").read_text()
    abi = next(line.removeprefix("-- Transition ABI ") for line in code.splitlines()
               if line.startswith("-- Transition ABI "))
    state = json.loads(abi)["state"]
    if top in SINGLETONS:
        assert dict(state) == {"maybe_full": 1, "ram": 634}, state
    sizes = sorted(width for name, width in state if name.endswith((".Memory", ".mem")))
    assert state and sizes == RAMS.get(top, []), (top, state)
    assert "theorem transition" in code and "theorem trace" in code
    print(f"PASS {top} {sum(w for _, w in state)} state bits, outputs and finite traces", flush=True)


def corrupt_write(root, top):
    # Flip data *inside* the emitted memory. A proof with the RAM black-boxed
    # or a read-only check of the wrapper would miss this counterexample.
    mutant = root / "mutant"
    shutil.copytree(root / "hw-graph", mutant)
    ram, = mutant.glob("ram_*.sv")
    old = ram.read_text()
    new = old.replace("<= W0_data;", "<= ~W0_data;", 1)
    assert new != old
    ram.write_text(new)
    run = subprocess.run

    def capture(*args, **kwargs):
        return run(*args, **{**kwargs, "capture_output": True})

    with patch("subprocess.run", capture):
        try:
            hw_equiv.prove(mutant, root / "release", top, mutant, lean)
        except subprocess.CalledProcessError as e:
            if b"counterexample" not in e.stdout + e.stderr:
                raise
        else:
            raise AssertionError("memory corruption passed the Lean miter")
    print("PASS Lean rejected a corrupted RAM write", flush=True)


def run(root, compiler, proofs):
    directory = root / "boom"
    elaborate_tile("boom", 64, directory, root, UPSTREAM, False)
    events = directory / "events.fcb"
    design = Events(events)
    tile = root / "tile"
    tile.mkdir()
    report = json.loads(subprocess.check_output(
        [compiler, events, "hw-graph", "--separate-always", "--observe-map",
         Path(__file__).resolve().parents[1] / "formal/NativeObservations.json"], cwd=tile,
    ))
    assert report["backend"] == "hw" and not report["fallback"]
    # This RAM exists in the full MSHR implementation on each path.
    # Its depth is not a power of two, so test all five-bit addresses.
    reference = root / "reference"
    reference.mkdir()
    subprocess.run([compiler, events, "release", "--separate-always"], cwd=reference, check=True)
    compare_sdq(tile, reference, root / "sdq")
    if proofs:
        proofs.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / "sdq/HWEquiv.lean", proofs / "sdq_17x64.lean")
    for top in (*UNITS, *RAMS):
        compare(root / top, top, design, compiler, tile)
        if proofs:
            proofs.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / top / "HWEquiv.lean", proofs / f"{top}.lean")
    victim = min(QUEUES, key=QUEUES.get)
    corrupt_write(root / victim, victim)
    compare_layout(tile, reference, proofs or root / "full-tile")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", type=Path, default=TOOLS / "direct")
    parser.add_argument("--proofs", type=Path, help="retain the checked Lean sources")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), args.direct.resolve(), args.proofs)
