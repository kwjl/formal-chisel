"""Bind the live AXI scheduler, burst counters, source tags and command queues."""

import hashlib
import json

from fabric_proof import FORMAL, module_proof


def bridge_module(out, name):
    # The typed views prove individual components. Pin the complete parent
    # wiring, including command packing, reorder indexes and write enables.
    sv = (out / "NativeAXI4TL.sv").read_bytes()
    parent, end, children = sv.partition(b"endmodule")
    if (
        not end
        or hashlib.sha256(parent).hexdigest()
        != "ebe4f50ab5b76094dbde4402b06939b6436069a1c8f921339f0ea9d51cb6afab"
    ):
        raise ValueError("unexpected AXI bridge parent wiring")
    if children.count(b"assign head = data[rd];") != 1:
        raise ValueError("unexpected AXI bridge queue head")
    binding = json.loads((FORMAL / "modules.json").read_text())[name]
    return module_proof(out, name, binding)


def certificate(out):
    code, theorem = bridge_module(out, "Bridge").split("@depths@")
    for depth in (2, 4, 8, 16):
        code += (
            theorem.replace("@depth@", str(depth))
            .replace("@ptr@", str(depth.bit_length() - 1))
            .replace("@width@", str(depth.bit_length()))
        )
    return code + "\nend NativeSystem.BridgeRTL\n"
