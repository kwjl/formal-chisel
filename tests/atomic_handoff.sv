// Both harts execute atom.hex over a stalling TileLink fabric. The word
// at +0x2000 carries the atomics. +0x2040 is the synchronization flag.
`define ATOMIC_RVFI
module test;
  reg clock = 0, reset = 1;
  always #5 clock = ~clock;
  integer cycle = 0;
  wire valid, fault, ready;
  wire error = 0;
  wire [31:0] address;
  wire [127:0] wdata;
  wire [15:0] wmask;
  reg [127:0] mem [0:7];
  wire word = address[31:7] == (32'h80002000 >> 7);
  wire [2:0] row = address[6:4];
  reg [31:0] prog [0:31];
  wire [4:0] idx = {address[6:4],2'd0};
  initial $readmemh("atom.hex",prog);
  wire [127:0] rdata = address == 32'h10000 ? 128'h00000013_00028067_01f29293_00100293 :
    address[31:7]==(32'h80000000 >> 7) ? {prog[idx+3],prog[idx+2],prog[idx+1],prog[idx]} : word ? mem[row] : 128'd0;
  wire [1:0] msip = 0, mtip = 0, meip = 0, seip = 0;
  `include "tiles.svh"
  generate
    if (1) begin : hart_zero
      `define RVFI_TILE tile_0
      `define RVFI_RES "atom0.pins"
      `ifdef HART0_ROCKET
        `define RVFI_ROCKET
      `endif
      `define RVFI_LOG "atom0.rvfi"
      `include "pair.svh"
      `undef RVFI_LOG
      `undef RVFI_ROCKET
      `undef RVFI_RES
      `undef RVFI_TILE
    end
    if (1) begin : hart_one
      `define RVFI_TILE tile_1
      `define RVFI_RES "atom1.pins"
      `ifdef HART1_ROCKET
        `define RVFI_ROCKET
      `endif
      `define RVFI_LOG "atom1.rvfi"
      `include "pair.svh"
      `undef RVFI_LOG
      `undef RVFI_ROCKET
      `undef RVFI_RES
      `undef RVFI_TILE
    end
  endgenerate
  assign platform_ready = cycle[2:0] > 2;
  assign pause = 0;
  assign memory_fault = 0;
  reg accepted = 0;
  reg [3:0] accepted_tag;
  reg [127:0] accepted_data;
  assign resp_valid = accepted;
  assign resp_tag = accepted_tag;
  assign resp_data = accepted_data;
  assign resp_error = 0;
  // The two producers each publish one 64-byte line per address.
  // Check C payloads independently of the memory-command data.
  integer lane, h, c = 0, writes = 0;
  function automatic [127:0] expected(input integer beat);
    case (beat)
      0: expected = 1;
      4: expected = 5;
      8: expected = 2;
      12: expected = 7;
      default: expected = 0;
    endcase
  endfunction
  function automatic [31:0] line(input integer beat);
    line = beat[2] ? 32'h80002000 : 32'h80002040;
  endfunction
  always @(negedge clock) if (hart_zero.done && hart_one.done) begin
    if (c != 16 || writes != 16 || mem[0] !== 7 || mem[4] !== 2)
      $fatal(1, "incomplete atomic handoff");
    $display("PASS handoff atomics, %0d dirty beats, cycle %0d", c, cycle);
    $finish;
  end
  initial for (lane=0; lane<8; lane=lane+1) mem[lane] = 0;
  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (cycle == 24) reset <= 0;
    if (cycle == 4000) $fatal(1, "handoff timeout");
    accepted <= valid && ready;
    accepted_tag <= tag;
    accepted_data <= rdata;
    if (!reset) begin
      if (fault) $fatal(1, "coherence fault");
      for (h=0; h<2; h=h+1)
        if (auto_buffer_out_c_valid[h] && auto_buffer_out_c_ready[h] &&
            (auto_buffer_out_c_bits_opcode[h] == 5 || auto_buffer_out_c_bits_opcode[h] == 7)) begin
          if (c >= 16 || h != c[3] || auto_buffer_out_c_bits_address[h] !== line(c) ||
              auto_buffer_out_c_bits_data[h] !== expected(c))
            $fatal(1, "unexpected dirty C beat %0d from hart %0d", c, h);
          c = c + 1;
        end
      if (valid && ready && |wmask) begin
        if (writes >= c || wmask !== 16'hffff || address !== line(writes) + 16*writes[1:0]
            || wdata !== expected(writes)) $fatal(1, "unexpected write at %h", address);
        writes <= writes + 1;
        for (lane=0; lane<16; lane=lane+1)
          if (wmask[lane]) mem[row][8*lane+:8] <= wdata[8*lane+:8];
      end
    end
  end
endmodule

`undef ATOMIC_RVFI
