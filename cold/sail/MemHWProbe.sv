// Preserve the stage-one rejection decision at the DCache cut.
module RocketStoreProbe(input clock, output nack);
  Rocket_DCache dut(.clock(clock));
  assign nack = dut.s1_nack;
endmodule
