// The redirect applies to an older instruction in MEM or WB.
module RocketRedirect(input clock, output redirected);
  Rocket_Rocket dut(.clock(clock));
  assign redirected = dut.ibuf_io_kill;
endmodule
