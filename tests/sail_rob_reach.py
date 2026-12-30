"""Bind the ROB allocation, cancellation, pointer and compact SRAM cones to CIRCT."""

from pathlib import Path


def bindings():
    base = {
        "dut.rob_head": 5,
        "dut.rob_tail": 5,
        "dut.rob_state": 2,
        "dut.reset": 1,
        "dut.io_brupdate_b2_mispredict": 1,
    }
    masks = {"younger": 32, "sameRow": 32, "later": 3}
    commits = {f"c{i}": 1 for i in range(3)}
    branch = {"dut.io_brupdate_b2_uop_rob_idx": 7}
    enq = {f"dut.io_enq_valids_{i}": 1 for i in range(3)}
    mem = "dut.rob_compact_uop_mem_ext."
    valids = {}
    for i in range(3):
        prefix = "dut.rob_val" + (f"_{i}" if i else "")
        bank = {f"{prefix}_{k}": 1 for k in range(32)}
        valids.update(bank)
        yield (
            f"valid{i}",
            base | masks | {f"c{i}": 1, f"dut.io_enq_valids_{i}": 1} | bank,
            {k + ".next": 1 for k in bank},
        )
    yield "masks", {"dut.rob_head": 5} | branch, masks
    yield "commit", commits, {f"dut.io_commit_valids_{i}": 1 for i in range(3)}
    yield (
        "pointers",
        base
        | branch
        | {"dut.r_partial_row": 1, "dut.io_enq_partial_stall": 1}
        | enq
        | commits
        | valids,
        {
            "dut.rob_head.next": 5,
            "dut.rob_tail.next": 5,
            "dut.r_partial_row.next": 1,
            mem + "R0_addr": 5,
            mem + "R0_en": 1,
            mem + "W0_addr": 5,
            mem + "W0_en": 1,
            mem + "W0_mask": 3,
        },
    )
    yield (
        "mode",
        {
            "dut.reset": 1,
            "dut.rob_state": 2,
            "dut.rob_head": 5,
            "dut.rob_tail": 5,
            "dut.REG_1": 1,
            "dut.REG_3": 1,
        }
        | enq
        | {f"dut.io_enq_uops_{i}_is_unique": 1 for i in range(3)}
        | valids,
        {"dut.rob_state.next": 2},
    )
    yield (
        "blocks",
        {"thrown": 1, "dut.REG": 1, "dut.REG_2": 1, "dut.block_commit_REG_1": 1},
        {
            "dut." + k + ".next": 1
            for k in (
                "REG",
                "REG_1",
                "REG_2",
                "REG_3",
                "block_commit_REG",
                "block_commit_REG_1",
                "block_commit_REG_2",
            )
        },
    )
    data = {
        f"dut.io_enq_uops_{i}_{field}": width
        for i in range(3)
        for field, width in (
            ("is_fencei", 1),
            ("ftq_idx", 5),
            ("uses_ldq", 1),
            ("uses_stq", 1),
            ("dst_rtype", 2),
            ("ldst", 6),
            ("pdst", 7),
            ("stale_pdst", 7),
        )
    }
    yield "payload", data, {mem + "W0_data": 90}
    for i in range(3):

        def regs(prefix, ns):
            return {
                "dut.rob_compact_uop_bypassed_" + prefix + (f"_{k}" if k else ""): w
                for k, w in zip(ns, (5, 1, 30))
            }

        recent = regs("REG", range(3 * i, 3 * i + 3))
        delay = regs("r", range(6 * i, 6 * i + 6, 2))
        older = regs("r", range(6 * i + 1, 6 * i + 6, 2))
        fields = {
            k: w for k, w in data.items() if k.startswith(f"dut.io_enq_uops_{i}_")
        }
        yield (
            "forward",
            {"dut.rob_tail": 5, f"dut.io_enq_valids_{i}": 1} | fields | delay,
            {k + ".next": w for k, w in (recent | delay | older).items()},
        )
    yield (
        "routed",
        {"reset": 1, "rob.rob_tail": 5, "rob.rob_tail_lsb": 2},
        {"rob.reset": 1} | {f"rob.io_enq_uops_{i}_rob_idx": 7 for i in range(3)},
        "BoomCore",
    )


def rob_reach_views(product, out):
    from comb_proof import extract

    probe = Path(__file__).resolve().parents[1] / "cold/sail/RobReachProbe.sv"
    rtl = (product / "BoomTile.sv").read_text() + "\n" + probe.read_text()
    (label, args, results), *others = bindings()
    # Cross the middle dispatch index with the third lane in a private
    # copy of the linked core. The valid bit and payload pins stay intact.
    marker = "module BoomCore("
    pin = ".io_enq_uops_1_rob_idx          (dis_uops_1_rob_idx)"
    if rtl.count(marker) != 1 or rtl.count(pin) != 1:
        raise ValueError("unexpected BOOM dispatch binding")
    core = rtl[rtl.index(marker) :].split("endmodule", 1)[0] + "endmodule"
    bad = core.replace(marker, "module CrossedRobCore(").replace(
        pin, pin.replace("dis_uops_1", "dis_uops_2")
    )
    _, route_inputs, route_outputs, _ = next(v for v in others if v[0] == "routed")
    others.append(("crossed", route_inputs, route_outputs, "CrossedRobCore"))
    code = extract(
        rtl + "\n" + bad,
        "RobReachProbe",
        args,
        results,
        label,
        slice=True,
        views=others,
    )
    code += extract(
        rtl,
        "RobReachRam",
        {"raddr": 5, "ren": 1, "waddr": 5, "wen": 1, "wdata": 90, "mask": 3},
        {"data": 90},
        "sram",
        state={"ram.Memory": 2880, "ram._R0_en_d0": 1, "ram._R0_addr_d0": 5},
        array_registers=True,
        indexed_arrays=True,
    )
    out.write_text(
        "import Std.Tactic.BVDecide\nnamespace RobReachViews\n"
        "set_option maxRecDepth 30000\nset_option maxHeartbeats 8000000\n"
        + code
        + "\nend RobReachViews\n"
    )
