// Preserve the issue and completion cuts for both proofs of the live scheduler.
module AXIProbe(input clock, output [7:0] taps);
  NativeAXIIssue dut(.clock(clock));
  assign taps = {dut.issue, dut.writing, dut.local_completion, dut.allocate,
                 dut.push_r, dut.push_b, dut.selected_read, dut.selected_write};
endmodule
