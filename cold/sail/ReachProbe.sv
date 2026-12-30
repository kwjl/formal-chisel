// Expose controls and addresses that CIRCT otherwise optimizes away.
// The instance pins and register updates are read through hierarchical cuts.
module ReachProbe(
  input clock,
  output blocked, mredirect, replayEX, trigger,
  output [38:0] misaligned,
  output flush, killed
);
  Rocket_Rocket dut(.clock(clock));
  assign blocked = dut._GEN_70;
  assign mredirect = dut.take_pc_mem;
  assign replayEX = dut._GEN_21;
  assign trigger = dut._wire_9;
  assign misaligned = dut._GEN_26;
  assign flush = dut.take_pc_wb;
  assign killed = dut.ctrl_killd;
endmodule
