"""Verify the live atomic ALU and the optional AXI command and D decoder."""

import json

from bridge_proof import bridge_module
from fabric_proof import FORMAL, module_proof


def certificate(out):
    proof = (FORMAL / "Atomic.lean").read_text().removeprefix("import Std")
    # Transaction.transactions proves the update condition and modified
    # payload, sector_io checks the saved data. Wiring checks the state write.
    binding = json.loads((FORMAL / "modules.json").read_text())["AtomicALU"]
    proof += "\nnamespace AtomicRTL\n" + module_proof(out, "AtomicALU", binding)
    bridge = out / "NativeAXI4TL.sv"
    if bridge.is_file():
        proof += bridge_module(out, "AtomicBridge")
    return proof + "\nend AtomicRTL\n"
