// One real native tile with a stalled TileLink fabric and 64 KiB of RAM.
// The monitor is passive. Its only program input comes from the tile.
module test;
  reg clock = 0, reset = 1;
  always #5 clock = ~clock;
  integer cycle = 0;
  wire valid, ready, fault;
  wire [31:0] address;
  wire [127:0] wdata;
  wire [15:0] wmask;
  wire [0:0] msip = 0, mtip = 0, meip = 0, seip = 0;
  `include "tiles.svh"

  assign platform_ready = cycle[1:0] != 0;
  assign pause = 0;
  assign memory_fault = 0;
  reg [31:0] ram [0:16383];
  wire [13:0] off = {address[15:4],2'b00};
  wire [127:0] rdata = address == 32'h10000 ? 128'h00000013_00028067_01f29293_00100293 :
    address[31:16] == 16'h8000 ? {ram[off+3],ram[off+2],ram[off+1],ram[off]} : 128'b0;
  reg accepted = 0;
  reg [3:0] accepted_tag;
  reg [127:0] accepted_data;
  assign resp_valid = accepted;
  assign resp_tag = accepted_tag;
  assign resp_data = accepted_data;
  assign resp_error = 0;

  integer lane, words, count;
  initial begin
    if (!$value$plusargs("words=%d",words) || !$value$plusargs("count=%d",count))
      $fatal(1, "missing image size or retirement count");
    for (lane=0; lane<16384; lane=lane+1) ram[lane] = 0;
    $readmemh("program.hex",ram,0,words-1);
  end
  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (cycle == 24) reset <= 0;
    if (cycle == 20000) $fatal(1, "RVFI retirement timeout");
    if (!reset && fault) $fatal(1, "TileLink fault");
    accepted <= valid && ready;
    accepted_tag <= tag;
    accepted_data <= rdata;
    if (!reset && valid && ready && |wmask) begin
      if (address[31:16] !== 16'h8000) $fatal(1, "out-of-range write");
      for (lane=0; lane<16; lane=lane+1)
        if (wmask[lane]) ram[off+(lane/4)][8*(lane%4)+:8] <= wdata[8*lane+:8];
    end
  end
  `include "retire.svh"
  `ifdef BOOM
    `define RVFI_TILE tile_0
    `include "boom.svh"
    `undef RVFI_TILE
  `else
    `include "rocket.svh"
  `endif
endmodule
