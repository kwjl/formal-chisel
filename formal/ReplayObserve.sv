module MSHRProbe(input clock, output done, output store, output hit);
  BoomMSHR dut(.clock(clock));
  assign done = dut.refill_done;
  assign store = dut._GEN_31;
  assign hit = dut.is_hit;
endmodule

// Preserve the winner and accepted-valid cuts for the acquire counter.
module GrantHoldProbe(input clock, output win, output fire, output sdq);
  BoomMSHRFile dut(.clock(clock));
  assign sdq = dut.sdq_rdy;
  assign win = dut.winner_4;
  assign fire = dut.io_mem_acquire_valid_0;
endmodule

// Expose combinational cuts that the optimizer could otherwise inline.
module PrivateDCacheProbe(
  input clock,
  output tap__s1_valid_T_8,
  output tap__s0_send_resp_or_nack_T_1,
  output tap_wb_fire,
  output tap_prober_fire,
  output tap__s0_type_T_1,
  output [15:0] tap_s0_req_0_uop_br_mask,
  output tap_s0_req_0_uop_uses_ldq,
  output tap_s2_store_failed,
  output tap_s0_req_0_uop_uses_stq,
  output tap_s2_hit_0,
  output tap_s2_nack_victim_0,
  output tap_s2_nack_wb_0,
  output tap_s2_sc_fail,
  output tap_s2_send_nack_0,
  output [1:0] tap_prober_io_block_state_state,
  output tap_s2_send_resp_0,
  output tap_io_lsu_req_ready_0,
  output [127:0] tap_size_dat_padded,
  output tap_s2_lrsc_addr_match_0
);
  BoomNonBlockingDCache dut(.clock(clock));
  assign tap__s1_valid_T_8 = dut._s1_valid_T_8;
  assign tap__s0_send_resp_or_nack_T_1 = dut._s0_send_resp_or_nack_T_1;
  assign tap_wb_fire = dut.wb_fire;
  assign tap_prober_fire = dut.prober_fire;
  assign tap__s0_type_T_1 = dut._s0_type_T_1;
  assign tap_s0_req_0_uop_br_mask = dut.s0_req_0_uop_br_mask;
  assign tap_s0_req_0_uop_uses_ldq = dut.s0_req_0_uop_uses_ldq;
  assign tap_s2_store_failed = dut.s2_store_failed;
  assign tap_s0_req_0_uop_uses_stq = dut.s0_req_0_uop_uses_stq;
  assign tap_s2_hit_0 = dut.s2_hit_0;
  assign tap_s2_nack_victim_0 = dut.s2_nack_victim_0;
  assign tap_s2_nack_wb_0 = dut.s2_nack_wb_0;
  assign tap_s2_sc_fail = dut.s2_sc_fail;
  assign tap_s2_send_nack_0 = dut.s2_send_nack_0;
  assign tap_prober_io_block_state_state = dut.prober_io_block_state_state;
  assign tap_s2_send_resp_0 = dut.s2_send_resp_0;
  assign tap_io_lsu_req_ready_0 = dut.io_lsu_req_ready_0;
  assign tap_size_dat_padded = dut.size_dat_padded;
  assign tap_s2_lrsc_addr_match_0 = dut.s2_lrsc_addr_match_0;
endmodule
