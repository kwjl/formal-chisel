// Sparse clock log for independent replay in Lean. Called before the RVFI
// monitor can finish simulation. Never read the monitor's dispatch table,
// register shadow, counters, prior store value or computed RVFI fields.
integer pins;
initial begin
  pins = 0;
  if ($test$plusargs("pins")) begin
    pins = $fopen("pins.txt","w");
    if (pins == 0) $fatal(1,"cannot open pin trace");
  end
end
`ifdef BOOM
`define PINWRITE(N) \
  if (`RF.io_write_ports_``N``_valid) \
    $fdisplay(pins, "W %0d %0d %0d", N, `RF.io_write_ports_``N``_bits_addr, `RF.io_write_ports_``N``_bits_data);
`define PINALLOC(N) \
  if (`ROB.io_enq_valids_``N) \
    $fdisplay(pins,"D %0d %0d %0d %0d %0d %0d %0d %0d %0d",N, \
      `ROB.io_enq_uops_``N``_rob_idx,tile_0.core.io_lsu_dis_uops_``N``_bits_debug_pc, \
      tile_0.core.io_lsu_dis_uops_``N``_bits_debug_inst, \
      `ROB.io_enq_uops_``N``_dst_rtype == 0 ? `ROB.io_enq_uops_``N``_pdst : 8'd128, \
      `ROB.io_enq_uops_``N``_uses_ldq,`ROB.io_enq_uops_``N``_uses_stq, \
      `ROB.io_enq_uops_``N``_uses_ldq ? tile_0.core.io_lsu_dis_uops_``N``_bits_ldq_idx[4:0] : 5'd0, \
      `ROB.io_enq_uops_``N``_uses_stq ? tile_0.core.io_lsu_dis_uops_``N``_bits_stq_idx[4:0] : 5'd0);
`define PINRETIRE(N) \
  if (`ROB.io_commit_arch_valids_``N) \
    $fdisplay(pins,"B %0d %0d %0d %0d %0d %0d",N,`ROB.rob_head, \
      `ROB.io_commit_uops_``N``_dst_rtype == 0 ? `ROB.io_commit_uops_``N``_pdst : 8'd128, \
      `ROB.io_commit_uops_``N``_dst_rtype == 0 ? `ROB.io_commit_uops_``N``_ldst[4:0] : 5'd0, \
      `ROB.io_commit_uops_``N``_uses_ldq,`ROB.io_commit_uops_``N``_uses_stq);
// Preserve the input order of RetireViews.boomSlotsPacked and
// WindowRTL.tick. The sampled valid and busy banks include invalid rows.
`define ROWS(X) { \
    `ROB.X``_31,`ROB.X``_30,`ROB.X``_29,`ROB.X``_28,`ROB.X``_27,`ROB.X``_26,`ROB.X``_25,`ROB.X``_24, \
    `ROB.X``_23,`ROB.X``_22,`ROB.X``_21,`ROB.X``_20,`ROB.X``_19,`ROB.X``_18,`ROB.X``_17,`ROB.X``_16, \
    `ROB.X``_15,`ROB.X``_14,`ROB.X``_13,`ROB.X``_12,`ROB.X``_11,`ROB.X``_10,`ROB.X``_9,`ROB.X``_8, \
    `ROB.X``_7,`ROB.X``_6,`ROB.X``_5,`ROB.X``_4,`ROB.X``_3,`ROB.X``_2,`ROB.X``_1,`ROB.X``_0 }
`define WB(N) {`ROB.io_wb_resps_``N``_valid,`ROB.io_wb_resps_``N``_bits_uop_rob_idx}
`define CLR(N) {`ROB.io_lsu_clr_bsy_``N``_valid,`ROB.io_lsu_clr_bsy_``N``_bits}
task automatic sample_pins;
  integer j;
  begin
    $fwrite(pins,"C %0d %0d %0d %0d %0d",cycle,retiring,
       {`ROB.io_enq_valids_2,`ROB.io_enq_valids_1,`ROB.io_enq_valids_0},
       {`RF.io_write_ports_4_valid,`RF.io_write_ports_3_valid,`RF.io_write_ports_2_valid,
        `RF.io_write_ports_1_valid,`RF.io_write_ports_0_valid},`ROB.io_com_xcpt_valid);
    $fwrite(pins," %0d %0d %0d %0d %0d %0d",`ROB.rob_head,`ROB.rob_state,`ROB.block_commit_REG,
            `ROB.block_commit_REG_2,`ROB.io_csr_stall,`ROB.io_brupdate_b2_mispredict);
    $fwrite(pins," %0d %0d %0d %0d",`ROWS(rob_val),`ROWS(rob_bsy),`ROWS(rob_exception),`ROWS(rob_predicated));
    $fwrite(pins," %0d %0d %0d %0d",`ROWS(rob_val_1),`ROWS(rob_bsy_1),`ROWS(rob_exception_1),`ROWS(rob_predicated_1));
    $fwrite(pins," %0d %0d %0d %0d",`ROWS(rob_val_2),`ROWS(rob_bsy_2),`ROWS(rob_exception_2),`ROWS(rob_predicated_2));
    $fwrite(pins," %0d %0d %0d",`ROB.rob_tail,
            {`ROB.io_enq_uops_2_is_fence,`ROB.io_enq_uops_1_is_fence,`ROB.io_enq_uops_0_is_fence},
            {`ROB.io_enq_uops_2_is_fencei,`ROB.io_enq_uops_1_is_fencei,`ROB.io_enq_uops_0_is_fencei});
    $fdisplay(pins," %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",
              `WB(0),`WB(1),`WB(2),`WB(3),`WB(4),`WB(5),`WB(6),`CLR(0),`CLR(1),`CLR(2));
    if (|retiring) begin
      // Dump every address-ready entry with a matching head row, even
      // when its lane is inactive. Lean selects the saved dispatch index.
      for (j=0; j<24; j=j+1) begin
        if (ld_valid[j] && ld_rob[j][6:2] == `ROB.rob_head)
          $fdisplay(pins,"L %0d %0d %0d %0d",j,ld_rob[j],ld_addr[j],ld_size[j]);
        if (st_valid[j] && st_rob[j][6:2] == `ROB.rob_head)
          $fdisplay(pins,"S %0d %0d %0d %0d %0d",j,st_rob[j],st_addr[j],st_size[j],st_data[j]);
      end
    end
    `PINRETIRE(0)
    `PINRETIRE(1)
    `PINRETIRE(2)
    `PINWRITE(0)
    `PINWRITE(1)
    `PINWRITE(2)
    `PINWRITE(3)
    `PINWRITE(4)
    `PINALLOC(0)
    `PINALLOC(1)
    `PINALLOC(2)
  end
endtask
`undef ROWS
`undef WB
`undef CLR
`undef PINWRITE
`undef PINALLOC
`undef PINRETIRE
`else
`define CORE tile_0.core
task automatic sample_pins;
  begin
    $fwrite(pins,"C %0d %0d %0d %0d %0d",cycle,`CORE.csr_io_retire,
              `CORE.ll_wen,`CORE.rf_ext.W0_en,`CORE.csr_io_exception);
    // Every input of the CIRCT WB slice. Inactive data buses may carry X.
    $fwrite(pins," %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",
            `CORE.wb_reg_valid,`CORE.wb_reg_xcpt,`CORE.wb_reg_replay,
            `CORE.wb_ctrl_mem,`CORE.wb_ctrl_rocc,`CORE.wb_ctrl_wxd,`CORE.wb_ctrl_csr,
            `CORE.wb_reg_inst,`CORE.wb_reg_wdata,`CORE.io_dmem_s2_nack,
            {`CORE.io_dmem_s2_xcpt_ma_ld,`CORE.io_dmem_s2_xcpt_ma_st,
             `CORE.io_dmem_s2_xcpt_ae_ld,`CORE.io_dmem_s2_xcpt_ae_st,
             `CORE.io_dmem_s2_xcpt_pf_ld,`CORE.io_dmem_s2_xcpt_pf_st});
    $fdisplay(pins," %0d %0d %0d %0d %0d %0d %0d %0d %0d",
            `CORE.io_dmem_resp_valid,`CORE.io_dmem_resp_valid && `CORE.io_dmem_resp_bits_has_data,
            `CORE.io_dmem_resp_valid && `CORE.io_dmem_resp_bits_replay,
            `CORE.io_dmem_resp_valid ? `CORE.io_dmem_resp_bits_tag : 7'd0,
            `CORE.io_dmem_resp_valid && `CORE.io_dmem_resp_bits_has_data ? `CORE.io_dmem_resp_bits_data : 64'd0,
            `CORE.wb_ctrl_csr != 0 ? `CORE.csr.io_rw_rdata : 64'd0,
            `CORE.ll_arb.io_out_valid,`CORE.ll_arb.io_out_valid ? `CORE.ll_arb.io_out_bits_tag : 5'd0,
            `CORE.ll_arb.io_out_valid ? `CORE.ll_arb.io_out_bits_data : 64'd0);
    if (`CORE.csr_io_retire)
      $fdisplay(pins,"R %0d %0d %0d %0d %0d %0d %0d %0d %0d",
        `CORE.wb_reg_pc,`CORE.wb_reg_raw_inst,`CORE.wb_ctrl_wxd,`CORE.wb_ctrl_mem,
        `CORE.wb_ctrl_mem ? `CORE.wb_reg_wdata[39:0] : 40'd0,
        `CORE.wb_ctrl_mem ? `CORE.wb_reg_mem_size : 2'd0,
        `CORE.wb_ctrl_mem && `CORE.wb_ctrl_wxd ? `CORE.io_dmem_resp_valid && `CORE.io_dmem_resp_bits_has_data : 1'b0,
        `CORE.rf_ext.W0_en ? `CORE.rf_ext.W0_addr : 5'd0,
        `CORE.rf_ext.W0_en ? `CORE.rf_ext.W0_data : 64'd0);
    if (`CORE.mem_reg_valid && `CORE.mem_ctrl_mem && !`CORE.mem_ctrl_wxd)
      $fdisplay(pins,"M %0d %0d",`CORE.mem_reg_pc,`CORE.io_dmem_s1_data_data);
  end
endtask
`undef CORE
`endif
