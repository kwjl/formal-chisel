// Observe the same kill signal used inside the clocked Rocket ID process.
// The slice cuts other externally supplied signals at their instance pins.
module RocketDXProbe(input clock, output stalled);
  Rocket_Rocket dut(.clock(clock));
  assign stalled = dut.ctrl_killd;
endmodule
