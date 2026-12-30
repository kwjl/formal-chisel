// Internal combinational cuts to retain controls at the fetch stages.
module AdvanceProbe(
  input clock,
  output [38:0] prediction,
  output taken, branch, cacheKill, miss, suffix, replayA, replayB
);
  Rocket_Frontend frontend(.clock(clock));
  assign prediction = frontend.predicted_npc;
  assign taken = frontend._GEN_1;
  assign branch = frontend._GEN_57;
  assign cacheKill = frontend.icache_io_s2_kill;
  assign suffix = frontend._GEN;
  assign replayA = frontend._GEN_54;
  assign replayB = frontend._GEN_30;
  assign miss = frontend._GEN_5;
endmodule

module AdvanceCore(
  input clock,
  output blocked, wb, mem
);
  Rocket_Rocket core(.clock(clock));
  assign wb = core.take_pc_wb;
  assign mem = core.take_pc_mem;
  assign blocked = core._GEN_70;
endmodule

module AdvanceBuffer(input clock);
  Rocket_IBuf ibuf(.clock(clock));
endmodule
// Keep the IBuf clock typed as a seq.clock during CIRCT lowering even
// when its assertion keeps the original process in LLHD. This passive
// observer has no output driving the design and never supplies data.
module AdvanceClock(input clock, input value, output logic marker);
  always @(posedge clock) marker <= value;
endmodule
bind Rocket_IBuf AdvanceClock mark(.clock(clock),.value(io_pc[0]));
