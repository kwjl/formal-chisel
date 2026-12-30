"""BOOM integer issue banks, state transitions and transfers to ALU arbitration."""


def paths():
    valid = {
        "valid": 1,
        "uop_iw_issued": 1,
        "uop_prs1_busy": 1,
        "uop_prs2_busy": 1,
        "uop_ppred_busy": 1,
        "uop_fu_code_0": 1,
    }
    tags = {"rob_idx": 7, "pdst": 7, "prs1": 7, "prs2": 7, "br_mask": 16}
    flags = {
        "ppred": 5,
        "lrs1_rtype": 2,
        "lrs2_rtype": 2,
        "iw_p1_speculative_child": 3,
        "iw_p2_speculative_child": 3,
    }
    status = valid | {"uop_" + k: w for k, w in tags.items()}
    full = status | {"uop_" + k: w for k, w in flags.items()}
    dispatch = {
        "valid": 1,
        "bits_exception": 1,
        "bits_is_fence": 1,
        "bits_is_fencei": 1,
    }
    dispatch.update(
        {
            "bits_" + k[4:]: w
            for k, w in full.items()
            if k not in ("valid", "uop_iw_issued")
        }
    )
    for bank in range(3):
        col = f"col_{bank}."
        alu = f"alu_exe_unit_{bank}."
        yield (
            "acceptHW",
            {
                alu + "io_kill": 1,
                alu + "io_brupdate_b1_resolve_mask": 16,
                alu + "io_brupdate_b1_mispredict_mask": 16,
                alu + "io_arb_irf_reqs_0_ready": 1,
                alu + "io_arb_irf_reqs_1_ready": 1,
                alu + "io_arb_ftq_reqs_0_ready": 1,
                alu + "io_arb_ftq_reqs_1_ready": 1,
                alu + "arb_uop_bits_iw_p1_bypass_hint": 1,
                alu + "arb_uop_bits_iw_p2_bypass_hint": 1,
                alu + "arb_uop_bits_br_type": 4,
                alu + "arb_uop_bits_op1_sel": 2,
                alu + "arb_uop_bits_is_sfb": 1,
                alu + "io_arb_rebusys_0_valid": 1,
                alu + "io_arb_rebusys_0_bits_rebusy": 1,
                alu + "io_arb_rebusys_0_bits_uop_pdst": 7,
                alu + "arb_uop_bits_lrs1_rtype": 2,
                alu + "arb_uop_bits_lrs2_rtype": 2,
                alu + "arb_uop_valid": 1,
            }
            | {alu + "arb_uop_bits_" + k: w for k, w in tags.items()}
            | {f"alu_iss_unit.io_iss_uops_{bank}_valid": 1}
            | {f"alu_iss_unit.io_iss_uops_{bank}_bits_{k}": w for k, w in tags.items()},
            {alu + "io_squash_iss": 1, alu + "arb_uop_valid.next": 1}
            | {alu + "arb_uop_bits_" + k + ".next": w for k, w in tags.items()},
            "BoomCore",
        )
        yield (
            "selectHW",
            {"io_squash_grant": 1}
            | {
                col + f"slots_{j}.slot_{k}": w
                for j in range(16)
                for k, w in status.items()
            },
            {col + f"slots_{j}.io_grant": 1 for j in range(16)}
            | {f"io_iss_uops_{bank}_valid": 1}
            | {f"io_iss_uops_{bank}_bits_{k}": w for k, w in tags.items()},
            "IssueUnitBanked",
        )
        # Every dispatch lane broadcasts the same payload to all banks.
        # Their valid pins are routed separately by rotateHW.
        for lane in range(3):
            pins = {
                f"io_dis_uops_{lane}_{k}": w
                for k, w in dispatch.items()
                if k != "valid"
            }
            yield (
                "payloadHW",
                pins,
                {col + k: w for k, w in pins.items()},
                "IssueUnitBanked",
            )
        bank_view = (
            "bankHW",
            {
                "reset": 1,
                "io_squash_grant": 1,
                "io_brupdate_b1_mispredict_mask": 16,
                "io_brupdate_b1_resolve_mask": 16,
                "io_flush_pipeline": 1,
                "io_child_rebusys": 3,
                "io_pred_wakeup_port_valid": 1,
                "io_pred_wakeup_port_bits": 5,
                "io_wakeup_ports_0_bits_rebusy": 1,
            }
            | {
                f"io_wakeup_ports_{i}_{k}": w
                for i in range(5)
                for k, w in [("valid", 1), ("bits_uop_pdst", 7)]
            }
            | {col + f"io_dis_uops_{j}_ready_REG": 1 for j in range(3)}
            | {col + f"is_available_{j}": 1 for j in range(8)}
            | {
                col + f"io_dis_uops_{j}_{k}": w
                for j in range(3)
                for k, w in dispatch.items()
            }
            | {
                col + f"slots_{j}.slot_{k}": w
                for j in range(16)
                for k, w in full.items()
            },
            {col + f"io_dis_uops_{j}_ready_REG.next": 1 for j in range(3)}
            | {col + f"is_available_{j}.next": 1 for j in range(8)}
            | {
                col + f"slots_{j}.slot_{k}.next": w
                for j in range(16)
                for k, w in full.items()
            },
            "IssueUnitBanked",
        )
        # Split a large result tuple to bound Lean elaboration cost. Each
        # group observes exactly the same pre-edge signals, and all three
        # copies have to translate to byte-identical definitions.
        label, inputs, outputs, top = bank_view
        header = 3 + 8
        row_fields = len(full)
        for part in range(4):
            group = {
                key: width
                for pos, (key, width) in enumerate(outputs.items())
                if max(0, pos - header) // (4 * row_fields) == part
            }
            yield label + str(part), inputs, group, top
    yield (
        "rotateHW",
        {"reset": 1}
        | {f"col_sels_{k}": 3 for k in range(3)}
        | {f"io_dis_uops_{k}_valid": 1 for k in range(3)}
        | {f"col_{j}.io_dis_uops_{k}_ready": 1 for j in range(3) for k in range(3)},
        {f"col_sels_{k}.next": 3 for k in range(3)}
        | {f"io_dis_uops_{k}_ready": 1 for k in range(3)}
        | {f"col_{j}.io_dis_uops_{k}_valid": 1 for j in range(3) for k in range(3)},
        "IssueUnitBanked",
    )
