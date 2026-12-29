"""BOOM v4 LSU and DCache transitions, composed across two active edges."""

import json

from fabric_proof import FORMAL, module_proof


def modules(out):
    binding = json.loads((FORMAL / "modules.json").read_text())["TagBits"]
    src = module_proof(out, "TagBits", binding)
    return split_modules(src)


def split_modules(src):
    bits, proof = src.split("-- module Tag\n")
    return {
        "TagBits.lean": bits,
        "Tag.lean": proof,
        "TagLoad.lean": (FORMAL / "TagLoad.lean.in").read_text(),
    }
