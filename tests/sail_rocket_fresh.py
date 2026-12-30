"""CIRCT bindings for Rocket data array, arbiter and response selection."""

from pathlib import Path


def dut(**pins):
    return {"dut." + key: width for key, width in pins.items()}


def views():
    array = {
        "io_req_valid": 1,
        "io_req_bits_addr": 12,
        "io_req_bits_write": 1,
        "io_req_bits_wdata": 128,
        "io_req_bits_wordMask": 2,
        "io_req_bits_eccMask": 8,
        "io_req_bits_way_en": 4,
    }
    port = {
        "RW0_addr": 8,
        "RW0_en": 1,
        "RW0_wmode": 1,
        "RW0_wdata": 256,
        "RW0_wmask": 32,
    }

    def ram(i, signals):
        return {
            f"rockettile_dcache_data_arrays_{i}_ext." + k: w for k, w in signals.items()
        }

    yield "pins", array, ram(0, port) | ram(1, port), "Rocket_DCacheDataArray"
    top = "RocketFreshProbe"
    banks = {"RW0_rdata": 256}
    read = {"dut.data." + k: w for k, w in (ram(0, banks) | ram(1, banks)).items()}
    tag = {"physical": 20, "dut.rockettile_dcache_tag_array_ext.RW0_rdata": 88}
    yield "tagMatches", tag, {"hit": 4}, top
    yield (
        "selectData",
        read
        | {"hit": 4, "writeback": 1, "releaseWays": 4, "accepted": 1, "uncached": 1}
        | dut(
            auto_out_d_bits_data=128,
            uncachedReqs_0_addr=40,
            s1_valid=1,
            s1_did_read=1,
            s1_read_mask=2,
            s2_data_r=64,
            s2_data_r_1=64,
            auto_out_d_bits_opcode=3,
            auto_out_d_bits_source=1,
        ),
        dut(**{"s2_data_r.next": 64, "s2_data_r_1.next": 64}),
        top,
    )
    yield (
        "formatLoad",
        {
            "s2_req_cmd": 5,
            "s2_req_addr": 40,
            "s2_req_size": 2,
            "s2_req_signed": 1,
            "lrscCount": 7,
            "lrscAddr": 34,
            "s2_data_r": 64,
            "s2_data_r_1": 64,
        },
        {"io_cpu_resp_bits_data": 64},
        "Rocket_DCache",
    )
    yield (
        "arbitrate",
        {
            "store": 1,
            "drain": 1,
            "storeAddr": 12,
            "halves": 2,
            "ways": 4,
            "lanes": 8,
            "payload": 128,
            "fill": 1,
            "insert": 1,
            "fillAddr": 12,
            "releaseRead": 1,
            "releaseAddr": 12,
            "readMeta": 1,
            "writeMeta": 1,
        }
        | dut(
            refill_way=4,
            auto_out_d_bits_data=128,
            io_cpu_req_valid=1,
            io_cpu_req_bits_addr=40,
            io_cpu_req_bits_cmd=5,
            s1_did_read=1,
            s1_read_mask=2,
        ),
        {"dut.data." + k: v for k, v in array.items()}
        | dut(**{"s1_did_read.next": 1, "s1_read_mask.next": 2}),
        top,
    )


def rocket_fresh_views(product, out):
    from comb_proof import extract

    tile = (product / "RocketTile.sv").read_text()
    rtl = (
        tile
        + "\n"
        + (
            Path(__file__).resolve().parents[1] / "cold/sail/RocketFreshProbe.sv"
        ).read_text()
    )
    (name, args, outputs, top), *others = views()
    logic = extract(rtl, top, args, outputs, name, slice=True, views=others)
    for ram, label, bits, lanes, addr in (
        ("data_arrays_256x256", "data", 256, 32, 8),
        ("tag_array_64x88", "tags", 88, 4, 6),
    ):
        logic += extract(
            tile,
            "Rocket_rockettile_dcache_" + ram,
            {
                "RW0_addr": addr,
                "RW0_en": 1,
                "RW0_wmode": 1,
                "RW0_wdata": bits,
                "RW0_wmask": lanes,
            },
            {"RW0_rdata": bits},
            label,
            indexed_arrays=True,
            state={
                "_RW0_raddr_d0": addr,
                "_RW0_ren_d0": 1,
                "_RW0_rmode_d0": 1,
                "Memory": bits << addr,
            },
        )
    site = ".RW0_wdata ({4{io_req_bits_wdata[127:64]}})"
    if tile.count(site) != 1:
        raise ValueError("missing Rocket high bank write data")
    mutant = tile.replace(site, site.replace("127:64", "63:0"))
    logic += extract(mutant, top, args, outputs, "wrongBank", slice=True)
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace RocketFreshViews\nset_option maxRecDepth 20000\n"
        + logic
        + "\nend RocketFreshViews\n"
    )
