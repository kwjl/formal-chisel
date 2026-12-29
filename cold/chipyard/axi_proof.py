"""Bind the AXI channel and queue geometry to complete CIRCT transitions."""

import json

from fabric_proof import FORMAL, module_proof


def geometry(out):
    depth = json.loads((out / "fabric.json").read_text())["transactions"]
    if type(depth) is not int or depth not in (4, 8, 16):
        raise ValueError("Unsupported AXI memory proof depth")
    ptr = depth.bit_length() - 1
    return {
        "depth": depth,
        "ptr": ptr,
        "cursor": ptr + 1,
        "last": depth - 1,
        "tags": 4 * depth,
        "sectors": 28 * depth,
        "masks": 16 * depth,
        "payloads": 128 * depth,
        "beats": 64 * depth,
        "ids": ptr * depth,
    }


def certificate(out):
    """Specialize the ring semantics and existing safety proofs at this depth."""
    binding = json.loads((FORMAL / "modules.json").read_text())["Responses"]
    template = (FORMAL / "AXI.lean.in").read_text()
    template = template.replace("@NativeMemory@", (FORMAL / "Memory.lean.in").read_text())
    template = template.replace("@NativeResponses@", module_proof(out, "Responses", binding))
    for key, value in geometry(out).items():
        template = template.replace(f"@{key}@", str(value))
    return template


def refinement(out):
    """Prove the emitted memory controller implements the ring semantics."""
    binding = json.loads((FORMAL / "modules.json").read_text())["Memory"]
    return module_proof(out, "Memory", binding, params=geometry(out))
