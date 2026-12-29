module MSHRProbe(input clock, output done, output store, output hit);
  BoomMSHR dut(.clock(clock));
  assign done = dut.refill_done;
  assign store = dut._GEN_31;
  assign hit = dut.is_hit;
endmodule

// Preserve the winner and accepted-valid cuts for the acquire counter.
module GrantHoldProbe(input clock, output win, output fire);
  BoomMSHRFile dut(.clock(clock));
  assign win = dut.winner_4;
  assign fire = dut.io_mem_acquire_valid_0;
endmodule
