// Keep the fetch response input symbolic in the MEM redirect comparison.
module RecoveryProbe(
  input clock, response,
  output [38:0] halfPC,
  output redirect
);
  Rocket_Rocket dut(.clock(clock),.io_imem_resp_valid(response));
  assign halfPC = dut._GEN_26;
  assign redirect = dut.take_pc_mem;
endmodule
