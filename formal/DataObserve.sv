// The single-clock proof boundary for a replicated BOOM data bank.
// The parent DCache projection checks all eight physical bank bindings.
module DataBankProbe(
    input clock, input [7:0] readAddr, input readEnable,
    input [7:0] address, input valid, input [127:0] data, input [1:0] mask,
    output [127:0] result
);
  array_256x128 bank(
    .R0_clk(clock), .R0_addr(readAddr), .R0_en(readEnable), .R0_data(result),
    .W0_clk(clock), .W0_addr(address), .W0_en(valid), .W0_data(data), .W0_mask(mask)
  );
endmodule
