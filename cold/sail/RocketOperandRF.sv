// Register-file contract for the structural Moore comparison. The two
// asynchronous reads see the old row and WB writes on the rising edge.
module RocketRFRef(
  input [4:0] R0_addr, input R0_en, input R0_clk, output [63:0] R0_data,
  input [4:0] R1_addr, input R1_en, input R1_clk, output [63:0] R1_data,
  input [4:0] W0_addr, input W0_en, input W0_clk, input [63:0] W0_data
);
  var logic [63:0] Memory[0:30];
  always @(posedge W0_clk) begin
    if (W0_en) Memory[W0_addr] <= W0_data;
  end
  assign R0_data = R0_en ? Memory[R0_addr] : 64'bx;
  assign R1_data = R1_en ? Memory[R1_addr] : 64'bx;
endmodule
