// Preserve the internal cut points of the ROB and use a single CPU clock
// for both ports of the compact instruction memory.
module RobReachProbe(
  input clock,
  output [31:0] younger, sameRow,
  output [2:0] later,
  output c0, c1, c2, thrown
);
  Rob dut(.clock(clock));
  assign younger = dut.brupdate_b2_rob_clr_oh;
  assign sameRow = dut.brupdate_b2_rob_row_oh;
  assign later = dut.brupdate_b2_rob_bank_clr_oh;
  assign thrown = dut.exception_thrown;
  assign c0 = dut.will_commit_0;
  assign c1 = dut.will_commit_1;
  assign c2 = dut.will_commit_2;
endmodule

module RobReachRam(
  input clock,
  input [4:0] raddr,
  input ren,
  input [4:0] waddr,
  input wen,
  input [89:0] wdata,
  input [2:0] mask,
  output [89:0] data
);
  rob_compact_uop_mem_32x90 ram(
    .R0_addr(raddr), .R0_en(ren), .R0_clk(clock), .R0_data(data),
    .W0_addr(waddr), .W0_en(wen), .W0_clk(clock), .W0_data(wdata), .W0_mask(mask));
endmodule
