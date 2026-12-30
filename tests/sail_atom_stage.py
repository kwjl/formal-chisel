"""Translate the two physical S2 command and response paths and probe gates."""


def atom_stage_views(product, out):
    from comb_proof import extract

    code = "import Std.Tactic.BVDecide\nnamespace AtomStageViews\n"
    for boom in (True, False):
        if boom:
            unit = "BoomNonBlockingDCache"
            regs = {
                "lrsc_count": 7,
                "lrsc_addr": 34,
                "s2_req_0_addr": 40,
                "s2_req_0_uop_mem_cmd": 5,
                "s2_req_0_uop_mem_size": 2,
                "s2_req_0_uop_mem_signed": 1,
                "s2_type": 3,
                "s2_valid_REG": 1,
                "s2_nack_hit_0": 1,
                "s2_lr_REG": 1,
                "s2_sc_REG": 1,
                "s2_wb_idx_matches_0": 1,
                "s2_send_resp_REG": 1,
            }
            wires = {
                "size_dat_padded": 128,
                "s2_hit_0": 1,
                "_mshrs_io_req_0_ready": 1,
                "_mshrs_io_secondary_miss_0": 1,
            }
            outputs = [
                "s2_lr",
                "s2_sc",
                "_GEN_6",
                "_mshrs_io_req_0_valid_T_10",
                "s2_nack_0",
            ]
            data = "io_lsu_resp_0_bits_data"
            probe_regs = {"lrsc_count": 7}
            probe_wires = {"_prober_io_req_ready": 1}
        else:
            unit = "Rocket_DCache"
            regs = {
                "lrscCount": 7,
                "lrscAddr": 34,
                "s2_req_addr": 40,
                "s2_req_cmd": 5,
                "s2_req_size": 2,
                "s2_req_signed": 1,
                "uncachedInFlight_0": 1,
                "s2_pma_cacheable": 1,
                "doUncachedResp": 1,
            }
            wires = {"s2_data_word": 64, "s2_hit": 1, "s2_valid_masked": 1}
            outputs = [
                "s2_lr",
                "s2_sc",
                "s2_valid_hit_pre_data_ecc_and_waw",
                "s2_valid_cached_miss",
            ]
            data = "io_cpu_resp_bits_data"
            probe_regs = {
                "lrscCount": 7,
                "blockProbeAfterGrantCount": 3,
                "release_ack_wait": 1,
                "release_ack_addr": 32,
                "grantInProgress": 1,
                "s1_valid": 1,
                "s2_valid": 1,
                "auto_out_b_bits_address": 32,
            }
            probe_wires = {"metaArb__grant_T_3": 1, "releaseInFlight": 1}

        core = "Boom" if boom else "Rocket"
        rtl = (product / (core + "Tile.sv")).read_text()
        taps = wires | probe_wires | dict.fromkeys(outputs, 1)
        if boom:
            taps["s1_nack_0"] = 1
        rtl += "\nmodule StageProbe(input clock"
        rtl += "".join(f",output [{w - 1}:0] tap{k}" for k, w in taps.items())
        rtl += f");\n  {unit} dc(.clock(clock));\n"
        rtl += "".join(f"  assign tap{k} = dc.{k};\n" for k in taps)
        rtl += "endmodule\n"

        def ports(state, nets):
            return {"dc." + k: w for k, w in state.items()} | {
                "tap" + k: w for k, w in nets.items()
            }

        result = {"tap" + k: 1 for k in outputs} | {
            "dc." + ("io_lsu_resp_0_valid" if boom else "io_cpu_resp_valid"): 1,
            "dc." + data: 64,
        }
        views = [
            (
                core.lower() + "Probe",
                ports(probe_regs, probe_wires),
                {"dc.auto_out_b_ready": 1},
            )
        ]
        if boom:
            views.append(
                (
                    "latch",
                    {"taps1_nack_0": 1},
                    {
                        "dc." + k + ".next": 1
                        for k in ("s2_nack_hit_0", "s2_lr_REG", "s2_sc_REG")
                    },
                )
            )
        code += extract(
            rtl,
            "StageProbe",
            ports(regs, wires),
            result,
            core.lower(),
            slice=True,
            views=views,
        )
    out.write_text(code + "end AtomStageViews\n")
