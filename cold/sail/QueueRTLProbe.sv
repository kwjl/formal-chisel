module QueueRTLProbe(
  input clock,
  output stores, loadHazard, storeHazard, integerResponse, floatResponse, forwarded, ordering,
  output [5:0] storeTag,
  output [39:0] address,
  output [7:0] mask,
  output [63:0] fwdWord,
  output [15:0] respMask,
  output intFile, fpFile
);
  LSU dut(.clock(clock));
  assign stores = dut.do_st_search_0;
  assign storeTag = dut.lcam_stq_idx_0;
  assign address = dut.lcam_addr_0;
  assign mask = dut._lcam_mask_mask_T_14;
  assign loadHazard = dut._GEN_1135;
  assign storeHazard = dut._GEN_1161;
  assign integerResponse = dut.iresp_0_valid;
  assign floatResponse = dut.fresp_0_valid;
  assign forwarded = dut.wb_ldst_forward_valid_0;
  assign ordering = dut.ld_xcpt_valid;
  assign fwdWord = dut._GEN_1287;
  assign respMask = dut.iresp_0_bits_uop_br_mask;
  assign intFile = dut.send_iresp;
  assign fpFile = dut.send_fresp;
endmodule
