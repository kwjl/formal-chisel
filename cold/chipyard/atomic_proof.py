"""Verify the live atomic ALU and the optional AXI command and D decoder."""

import json

from bridge_proof import bridge_module
from fabric_proof import FORMAL, check_wiring, module_proof


def _check(src, *fragments):
    # Wiring and clocked assignments on either side of each cut.
    flat = " ".join(src.split())
    for fragment in fragments:
        if flat.count(fragment) != 1:
            raise ValueError(f"unexpected atomic datapath wiring at {fragment}")


def certificate(out):
    proof = (FORMAL / "Atomic.lean").read_text().removeprefix("import Std")
    sv = check_wiring((out / "NativeFabric.sv").read_text())
    _check(
        sv,
        "if (atomic_op_q[5] && !write_op_q && !resp_error) begin update_amo = 1;",
        "if (update_amo && lane == 0) payload_n = modified;",
        "if (save_result) result[{r,beat[r]}] <= saved;",
    )
    binding = json.loads((FORMAL / "modules.json").read_text())["AtomicALU"]
    proof += "\nnamespace AtomicRTL\n" + module_proof(out, "AtomicALU", binding)
    bridge = out / "NativeAXI4TL.sv"
    if bridge.is_file():
        proof += bridge_module(out, "AtomicBridge")
    return proof + "\nend AtomicRTL\n"
