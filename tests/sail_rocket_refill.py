"""CIRCT bindings for RocketTile GrantData consumption and refill writes."""

from pathlib import Path


def dut(**pins):
    return {"dut." + k: v for k, v in pins.items()}


def views():
    top = "RocketRefillProbe"
    fields = {
        "valid": 1,
        "bits_opcode": 3,
        "bits_param": 2,
        "bits_size": 4,
        "bits_source": 2,
        "bits_denied": 1,
        "bits_data": 128,
    }
    yield (
        "tile",
        {"auto_buffer_out_d_" + k: w for k, w in fields.items()}
        | {"dcache.auto_out_d_ready": 1},
        {
            "dcache.auto_out_d_" + k: (1 if k == "bits_source" else w)
            for k, w in fields.items()
        }
        | {"auto_buffer_out_d_ready": 1},
        "RocketTile",
    )
    yield (
        "grant",
        dut(
            reset=1,
            auto_out_d_valid=1,
            auto_out_d_bits_opcode=3,
            auto_out_d_bits_param=2,
            auto_out_d_bits_size=4,
            auto_out_d_bits_denied=1,
            auto_out_e_ready=1,
            release_state=4,
            blockUncachedGrant=1,
            s1_valid=1,
            s2_req_cmd=5,
            s2_req_addr=40,
            r_counter=8,
            grantInProgress=1,
        )
        | {"store": 1},
        dut(
            auto_out_d_ready=1,
            auto_out_e_valid=1,
            **{"r_counter.next": 8, "grantInProgress.next": 1},
        )
        | {"fill": 1, "insert": 1, "fillAddr": 12, "publish": 1, "tag": 22},
        top,
    )
    yield (
        "metadata",
        {
            "publish": 1,
            "tag": 22,
            "arb2": 1,
            "arb4": 1,
            "arb6": 1,
            "tag2": 22,
            "tag7": 22,
            "idx4": 6,
            "idx5": 6,
            "idx6": 6,
            "victim": 4,
            "wb": 4,
        }
        | dut(
            resetting=1,
            s2_req_addr=40,
            refill_way=4,
            io_cpu_req_valid=1,
            io_cpu_req_bits_addr=40,
        ),
        {
            "dut.rockettile_dcache_tag_array_ext.RW0_" + k: w
            for k, w in {
                "addr": 6,
                "en": 1,
                "wmode": 1,
                "wmask": 4,
                "wdata": 88,
            }.items()
        },
        top,
    )
    yield (
        "retain",
        {"acquire": 1, "phys": 20, "nack": 1}
        | dut(
            auto_out_a_ready=1,
            s2_pma_cacheable=1,
            s2_victim_way_r=2,
            s2_hit_state_state=2,
            s2_hit_way=4,
            refill_way=4,
            auto_out_d_bits_opcode=3,
            s1_valid=1,
            s1_req_cmd=5,
            s1_req_addr=40,
            s2_req_cmd=5,
            s2_req_addr=40,
            uncachedReqs_0_addr=40,
            s2_req_size=2,
        )
        | {"fire": 1},
        dut(
            auto_out_a_bits_address=32,
            auto_out_a_bits_opcode=3,
            auto_out_a_bits_size=4,
            auto_out_a_bits_source=1,
            **{"refill_way.next": 4, "s2_req_cmd.next": 5, "s2_req_addr.next": 40},
        ),
        top,
    )


def fabric():
    yield (
        "command",
        {"wr": 1, "payload": 128, "mask": 16, "base_addr": 32, "beat_num": 2},
        {"addr": 32},
        "NativeCommandFields",
    )
    yield (
        "capture",
        {
            "old": 128,
            "resp_data": 128,
            "reset": 1,
            "resp_valid": 1,
            "matching_response": 1,
            "wr": 1,
        },
        {"saved": 128, "we": 1},
        "NativeResultNext",
    )
    yield (
        "send",
        {"reply": 3, "error": 1, "active": 1, "exclusive": 1, "old": 128},
        {"returned": 128},
        "NativeDData",
    )


def rocket_refill_views(product, out):
    from comb_proof import extract

    def compile_group(sv, group):
        (name, inputs, outputs, top), *rest = group
        return extract(sv, top, inputs, outputs, name, slice=True, views=rest)

    rtl = (product / "RocketTile.sv").read_text() + (
        Path(__file__).resolve().parents[1] / "cold/sail/RocketRefillProbe.sv"
    ).read_text()
    logic = compile_group(rtl, views())
    logic += compile_group((product / "NativeFabric.sv").read_text(), fabric())
    site = "{r_beats1 & ~_r_counter1_T, 4'h0}"
    if rtl.count(site) != 1:
        raise ValueError("missing Rocket data refill sector selection")
    mutant = rtl.replace(site, site.replace("~", ""))
    _, inputs, outputs, top = next(view for view in views() if view[0] == "grant")
    logic += extract(mutant, top, inputs, outputs, "reverse", slice=True)
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace RocketRefillViews\n"
        + logic
        + "\nend RocketRefillViews\n"
    )
