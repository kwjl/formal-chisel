// Assign a dense per-hart retirement order to up to three events each edge.
// Unused lanes must deassert retire. Order on an invalid lane is ignored.
module RVFIOrder(
    input wire clock,
    input wire reset,
    input wire [2:0] retire,
    output wire [63:0] order0,
    output wire [63:0] order1,
    output wire [63:0] order2
);
  reg [63:0] count;
  assign order0 = count;
  assign order1 = count + {63'b0, retire[0]};
  assign order2 = order1 + {63'b0, retire[1]};
  always @(posedge clock)
    count <= reset ? 64'b0 : order2 + {63'b0, retire[2]};
endmodule
