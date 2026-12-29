"""Bind the outer BOOM load ports and generate typed CIRCT views."""

import json

from fabric_proof import FORMAL, module_proof
from permission_proof import check, module, pins

FIELDS = {
    "addr": 40,
    "uop_mem_size": 2,
    "uop_mem_signed": 1,
    "uop_mem_cmd": 5,
    "uop_ldq_idx": 6,
}
REPLY = {"valid": 1, "bits_uop_ldq_idx": 6, "bits_data": 64}


def tile_links(sv):
    """Trace both DCache ports to the LSU and both execution results to BoomCore."""
    tile = module(sv, "BoomTile")
    dc = pins(tile, "BoomNonBlockingDCache", "dcache")
    lsu = pins(tile, "LSU", "lsu")
    core = pins(tile, "BoomCore", "core")
    ports = {"req_ready": "_dcache_io_lsu_", "ll_resp_ready": "_lsu_io_dmem_"}
    for k in (
        "req_valid",
        "req_bits_0_valid",
        *("req_bits_0_bits_" + k for k in FIELDS),
    ):
        ports[k] = "_lsu_io_dmem_"
    for r in ("ll_resp_", "resp_0_"):
        for k in (*REPLY, "bits_uop_uses_stq", "bits_uop_uses_ldq"):
            ports[r + k] = "_dcache_io_lsu_"
    for unit, prefix in ((dc, "io_lsu_"), (lsu, "io_dmem_")):
        check(unit, {prefix + k: stem + k for k, stem in ports.items()})
    for unit, prefix in ((lsu, "io_core_"), (core, "io_lsu_")):
        check(
            unit,
            {
                prefix + side + "resp_0_" + k: "_lsu_io_core_" + side + "resp_0_" + k
                for k in ("valid", "bits_data")
                for side in "if"
            },
        )


def _proof(out, name):
    binding = json.loads((FORMAL / "modules.json").read_text())[name]
    return module_proof(out, name, binding)


def certificate(out):
    return _proof(out, "Load")


def miss(out):
    return _proof(out, "LoadMiss")


def lsu(out):
    tile_links((out / "BoomTile.sv").read_text())
    return _proof(out, "LoadLSU")
