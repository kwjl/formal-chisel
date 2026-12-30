"""Translate the BOOM store data path from the LSU to the DCache registers."""

from pathlib import Path


def fresh_views(product, out):
    from comb_proof import extract

    rtl = (product / "BoomTile.sv").read_text()
    probe = Path(__file__).resolve().parents[1] / "cold/sail/BoomFreshProbe.sv"
    # Corrupt the LSU-to-DCache payload in a second copy of the tile.
    # The submodules and all observation points remain identical.
    marker = "module BoomTile("
    pin = ".io_lsu_req_bits_0_bits_data    (_lsu_io_dmem_req_bits_0_bits_data)"
    if rtl.count(marker) != 1 or rtl.count(pin) != 1:
        raise ValueError("expected one BOOM store payload connection")
    tile = rtl[rtl.index(marker) :].split("endmodule", 1)[0] + "endmodule"
    broken = tile.replace(marker, "module BoomBrokenData(").replace(
        pin, pin[:-1] + " ^ 64'h100)"
    )
    code = extract(
        rtl + "\n" + probe.read_text() + "\n" + broken,
        "BoomFreshProbe",
        {"execLoad": 1, "retryLoad": 1, "deq": 1, "size": 2, "operand": 64},
        {"lsu.io_dmem_req_bits_0_bits_data": 64},
        "replicate",
        slice=True,
        views=[
            (
                "request",
                {"lsu.io_dmem_req_bits_0_bits_data": 64},
                {"dcache.io_lsu_req_bits_0_bits_data": 64},
                "BoomTile",
            ),
            (
                "broken",
                {"lsu.io_dmem_req_bits_0_bits_data": 64},
                {"dcache.io_lsu_req_bits_0_bits_data": 64},
                "BoomBrokenData",
            ),
            (
                "registers",
                {
                    "dc.io_lsu_req_ready_0": 1,
                    "dc.io_lsu_req_valid": 1,
                    "dc.io_lsu_req_bits_0_bits_data": 64,
                    "other": 1,
                    "replay": 64,
                    "dc.s1_req_0_data": 64,
                },
                {"dc.s1_req_0_data.next": 64, "dc.s2_req_0_data.next": 64},
            ),
        ],
    )
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace BoomFreshViews\n"
        + code
        + "\nend BoomFreshViews\n"
    )
