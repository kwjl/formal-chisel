// Observe ID kill and the final logical write port before RF address
// inversion and zero-register suppression.
module RocketOperandProbe(input clock, output stalled, output wen,
                         output [4:0] rd, output [63:0] wr);
  Rocket_Rocket dut(.clock(clock));
  assign stalled = dut.ctrl_killd;
  assign wen = dut._GEN_45;
  assign rd = dut._GEN_46;
  assign wr = dut.coreMonitorBundle_wrdata;
endmodule
