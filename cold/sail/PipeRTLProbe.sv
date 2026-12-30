// Preserve the DCache acceptance, hit and fill controls at observation cuts.
module PipeRTLCache(
  input clock, reset,
  output canAccept, meta2, meta3, meta4, meta6, alt, data1, data2, nack, hit, uncached, busGrant, cachedGrant, uncachedGrant, grantData
);
  Rocket_DCache dut(.clock(clock), .reset(reset));
  assign canAccept = dut._io_cpu_req_ready_T_4;
  assign meta2 = dut.metaArb_io_in_2_valid;
  assign meta3 = dut.metaArb_io_in_3_valid;
  assign meta4 = dut.metaArb_io_in_4_valid;
  assign meta6 = dut.metaArb_io_in_6_valid;
  assign alt = dut._GEN_47;
  assign data1 = dut._GEN_26;
  assign data2 = dut._GEN_25;
  assign nack = dut.s1_nack;
  assign hit = dut.s2_hit;
  assign uncached = dut.s2_valid_uncached_pending;
  assign busGrant = dut._io_errors_bus_valid_T;
  assign cachedGrant = dut.grantIsCached;
  assign uncachedGrant = dut.grantIsUncached;
  assign grantData = dut.grantIsUncachedData;
endmodule

module PipeRTLCore(
  input clock, reset,
  output hazard, retry, takeMem, takeWb,
  output use1, use2, define, amo, fence, fp, memory, divide,
  output [2:0] csr
);
  Rocket_Rocket dut(.clock(clock), .reset(reset));
  assign hazard = dut._GEN_70;
  assign retry = dut._GEN_21;
  assign takeMem = dut.take_pc_mem;
  assign takeWb = dut.take_pc_wb;
  assign use1 = dut.id_ctrl_rxs1;
  assign use2 = dut.id_ctrl_rxs2;
  assign define = dut.id_ctrl_wxd;
  assign amo = dut.id_ctrl_amo;
  assign fence = dut.id_ctrl_fence_i;
  assign fp = dut.id_ctrl_fp;
  assign memory = dut.id_ctrl_mem;
  assign divide = dut.id_ctrl_div;
  assign csr = dut.id_ctrl_csr;
endmodule
