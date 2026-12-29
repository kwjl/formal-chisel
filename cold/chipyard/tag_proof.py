"""BOOM v4 LSU and DCache transitions, composed across two active edges."""

import json

from fabric_proof import FORMAL, module_proof
from permission_proof import check, module, pins


def tile_links(sv):
    # The outer tile contains the processor, MMU and other unrelated units.
    # Check just its named bindings here. Lean proves the handshake identities
    # and all four MSHR connections from typed slices of the actual children.
    tile = module(sv, "BoomTile")
    links = {
        "req_valid": "_lsu_io_dmem_req_valid",
        "req_ready": "_dcache_io_lsu_req_ready",
        "s1_kill_0": "_lsu_io_dmem_s1_kill_0",
    }
    for typ, name, port in (
        ("BoomNonBlockingDCache", "dcache", "io_lsu_"),
        ("LSU", "lsu", "io_dmem_"),
    ):
        check(
            pins(tile, typ, name),
            {
                "clock": "clock",
                "reset": "reset",
                **{port + k: v for k, v in links.items()},
            },
        )


def modules(out):
    tile_links((out / "BoomTile.sv").read_text())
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
