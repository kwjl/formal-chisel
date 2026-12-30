// Name internal cuts in the request priority mux and frontend register.
module ConnectedProbe(
  input clock,
  output redirect,
  output [38:0] target
);
  Rocket_Rocket core(.clock(clock));
  assign redirect = core.take_pc_mem;
  assign target = core._GEN_26;
endmodule

module ConnectedFront(
  input clock,
  output replay,
  output [38:0] prediction
);
  Rocket_Frontend frontend(.clock(clock));
  assign replay = frontend.s2_replay;
  assign prediction = frontend.predicted_npc;
endmodule
