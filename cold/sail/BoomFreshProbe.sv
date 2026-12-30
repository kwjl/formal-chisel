// Read-only taps on the linked module definitions. Check the intervening
// BoomTile path in a separate CIRCT view of the original instance tree.
module BoomFreshProbe(
  input clock,
  output execLoad, retryLoad, deq, other,
  output [1:0] size, output [63:0] operand, replay
);
  LSU lsu(.clock(clock));
  BoomNonBlockingDCache dc(.clock(clock));
  assign execLoad = lsu.will_fire_load_agen_exec_0;
  assign retryLoad = lsu.will_fire_load_retry_0_will_fire;
  assign deq = lsu.stq_execute_queue_io_deq_ready;
  assign size = lsu._stq_execute_queue_io_deq_bits_uop_mem_size;
  assign operand = lsu._stq_execute_queue_io_deq_bits_data_bits;
  assign other = dc._GEN_0;
  assign replay = dc._mshrs_io_replay_bits_data;
endmodule
