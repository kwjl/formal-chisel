"""Translate the fetch stages, five-entry fetch queue and Rocket IBuf."""

from pathlib import Path


def advance_views(product, out):
    from comb_proof import extract

    rtl = (product / "RocketTile.sv").read_text()
    probe = Path(__file__).resolve().parents[1] / "cold/sail/AdvanceProbe.sv"
    front = {
        "s1_valid": 1,
        "s1_pc": 40,
        "s2_valid": 1,
        "s2_pc": 40,
        "_reg_1": 1,
        "_reg_2": 1,
    }
    inputs = {
        "io_cpu_req_valid": 1,
        "io_cpu_req_bits_pc": 40,
        "fq.io_enq_ready": 1,
        "fq.io_mask": 5,
        "icache.io_resp_valid": 1,
        "icache.io_resp_bits_data": 32,
        "s2_tlb_resp_miss": 1,
        "s2_btb_resp_bits_bridx": 1,
        "s2_tlb_resp_pf_inst": 1,
        "s2_tlb_resp_ae_inst": 1,
        "reset": 1,
        "auto_reset_vector_sink_in": 32,
    }
    outputs = {
        "fq.reset": 1,
        "fq.io_enq_valid": 1,
        "fq.io_enq_bits_pc": 40,
        "fq.io_enq_bits_data": 32,
        "fq.io_enq_bits_btb_taken": 1,
        "fq.io_enq_bits_btb_bridx": 1,
        "fq.io_enq_bits_replay": 1,
    }
    side = {
        "prediction": 39,
        "taken": 1,
        "branch": 1,
        "cacheKill": 1,
        "miss": 1,
        "suffix": 1,
        "replayA": 1,
        "replayB": 1,
    }
    code = extract(
        rtl + "\n" + probe.read_text(),
        "AdvanceProbe",
        {"frontend." + k: v for k, v in (front | inputs).items()} | side,
        {"frontend." + k: v for k, v in (outputs | next_state(front)).items()},
        "front",
        slice=True,
    )
    slot = {"pc": 40, "data": 32, "btb_taken": 1, "btb_bridx": 1, "replay": 1}
    q = {f"valid_{i}": 1 for i in range(5)}
    q |= {f"elts_{i}_{k}": v for i in range(5) for k, v in slot.items()}
    code += extract(
        rtl,
        "Rocket_ShiftQueue",
        q
        | {"reset": 1, "io_deq_ready": 1, "io_enq_valid": 1}
        | {"io_enq_bits_" + k: v for k, v in slot.items()},
        {"io_enq_ready": 1, "io_mask": 5, "io_deq_valid": 1}
        | {"io_deq_bits_" + k: v for k, v in slot.items()}
        | next_state(q),
        "queue",
        slice=True,
    )
    ib = {"_reg": 1, "buf_pc": 40, "buf_data": 32, "buf_replay": 1}
    code += extract(
        rtl + "\n" + probe.read_text(),
        "AdvanceBuffer",
        prefixed(
            ib
            | {"reset": 1, "io_kill": 1, "io_inst_0_ready": 1, "io_imem_valid": 1}
            | {"io_imem_bits_" + k: v for k, v in slot.items()}
        ),
        prefixed(
            {
                "io_imem_ready": 1,
                "io_inst_0_valid": 1,
                "io_pc": 40,
                "io_inst_0_bits_inst_bits": 32,
                "io_inst_0_bits_replay": 1,
                "io_inst_0_bits_rvc": 1,
            }
            | next_state(ib)
        ),
        "buffer",
        slice=True,
    )
    src = {
        "frontend.fq.io_deq_valid": 1,
        **{"frontend.fq.io_deq_bits_" + k: v for k, v in slot.items()},
        "core.ibuf.io_imem_ready": 1,
    }
    dst = {
        "core.ibuf.io_imem_valid": 1,
        **{"core.ibuf.io_imem_bits_" + k: v for k, v in slot.items()},
        "frontend.fq.io_deq_ready": 1,
    }
    code += extract(rtl, "RocketTile", src, dst, "link", slice=True)
    pin = ".io_imem_resp_bits_pc           (_frontend_io_cpu_resp_bits_pc)"
    if rtl.count(pin) != 1:
        raise ValueError("missing unique RocketTile response PC connection")
    crossed = rtl.replace(pin, pin[:-1] + " ^ 40'h4)")
    code += extract(crossed, "RocketTile", src, dst, "crossed", slice=True)
    code += extract(
        rtl + "\n" + probe.read_text(),
        "AdvanceCore",
        {"blocked": 1, "wb": 1, "mem": 1},
        {"core.ibuf.io_kill": 1, "core.ibuf.io_inst_0_ready": 1},
        "control",
        slice=True,
    )
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace AdvanceViews\n"
        "set_option maxRecDepth 8192\n" + code + "end AdvanceViews\n"
    )


def next_state(state):
    return {k + ".next": v for k, v in state.items()}


def prefixed(d):
    return {"ibuf." + k: v for k, v in d.items()}
