// Two real BOOM v4 harts, two cache lines aliasing in the directory and L1.
// Alternate the writer eight times. Each turn creates a second store miss
// before the fence. Check the entire observed dirty transfer history.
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
  wire word = address[31:6] == (32'h80002000 >> 6);
  wire alias_line = address[31:6] == (32'h80003000 >> 6);
  wire [2:0] row = {address[12],address[5:4]};
  // a0 = hart ID, t0 = 0x80002000, t1 = 0x80003000, a3 = 0x02000000
  // Repeat four times (unrolled):
  //   1: lw a1,0(t0) | bne a1,a0,1b | addi a1,a1,1 | sw a1,0(t0)
  //   sw a1,0(t1) | fence rw,rw | addi a0,a0,2 | nop
  // Hart 0 reports the final observed 8. Hart 1 waits for 9.
  // 2: lw a1,0(t0) | bne a1,a0,2b | sw a1,0(a3) | 3: j 3b
  wire [127:0] rdata = address == 32'h10000 ? 128'h00000013_00028067_01f29293_00100293 :
                       address == 32'h80000000 ? 128'h00001337_ffc28293_00002297_f1402573 :
                       address == 32'h80000010 ? 128'hfea59ee3_0002a583_020006b7_00628333 :
                       address == 32'h80000020 ? 128'h0330000f_00b32023_00b2a023_00158593 :
                       address == 32'h80000030 ? 128'hfea59ee3_0002a583_00000013_00250513 :
                       address == 32'h80000040 ? 128'h0330000f_00b32023_00b2a023_00158593 :
                       address == 32'h80000050 ? 128'hfea59ee3_0002a583_00000013_00250513 :
                       address == 32'h80000060 ? 128'h0330000f_00b32023_00b2a023_00158593 :
                       address == 32'h80000070 ? 128'hfea59ee3_0002a583_00000013_00250513 :
                       address == 32'h80000080 ? 128'h0330000f_00b32023_00b2a023_00158593 :
                       address == 32'h80000090 ? 128'hfea59ee3_0002a583_00000013_00250513 :
                       address == 32'h800000a0 ? 128'h00000013_00000013_0000006f_00b6a023 :
                       word || alias_line ? mem[row] : 128'd0;
  wire [1:0] msip = 0, mtip = 0, meip = 0, seip = 0;
  `include "tiles.svh"
  `ifdef PAIR_RVFI
  generate
    if (1) begin : hart_zero
      `define RVFI_TILE tile_0
      `define RVFI_LOG "hart0.rvfi"
      `include "pair.svh"
      `undef RVFI_LOG
      `undef RVFI_TILE
    end
    if (1) begin : hart_one
      `define RVFI_TILE tile_1
      `define RVFI_LOG "hart1.rvfi"
      `include "pair.svh"
      `undef RVFI_LOG
      `undef RVFI_TILE
    end
  endgenerate
  `endif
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

  // Passive evidence for the Lean replay. Record every post-reset
  // clock, live acquisition slot, accepted dirty C beat, memory command
  // and GrantData transfer. Use the actual D sink to sample its slot.
  integer trace = 0, client, slot, sink;
  initial if ($test$plusargs("record")) trace = $fopen("competing.pins", "w");
  always @(posedge clock) if (trace != 0 && !reset) begin
    $fdisplay(trace, "T %0d", cycle);
    for (slot=0; slot<8; slot=slot+1)
      if (manager.state[slot] != 0 && manager.acquire[slot])
        $fdisplay(trace, "L %0d %0d %0d", slot, manager.hart[slot], manager.base[slot]);
    for (client=0; client<2; client=client+1) begin
      if (auto_buffer_out_c_valid[client] && auto_buffer_out_c_ready[client] &&
          (auto_buffer_out_c_bits_opcode[client] == 5 || auto_buffer_out_c_bits_opcode[client] == 7))
        $fdisplay(trace, "C %0d %0d %0d", client, auto_buffer_out_c_bits_address[client],
          auto_buffer_out_c_bits_data[client]);
      if (auto_buffer_out_d_valid[client] && auto_buffer_out_d_ready[client] &&
          auto_buffer_out_d_bits_opcode[client] == 5) begin
        sink = auto_buffer_out_d_bits_sink[client];
        $fdisplay(trace, "D %0d %0d %0d %0d %0d", sink, client, manager.base[sink],
          manager.beat[sink], auto_buffer_out_d_bits_data[client]);
      end
    end
    if (valid && ready && (word || alias_line))
      $fdisplay(trace, "M %0d %0d %0d %0d", tag, address, wmask, |wmask ? wdata : rdata);
  end

  integer beats = 0, aliases = 0, h, lane, j;
  reg [1:0] main_live, alias_live;
  reg overlap = 0;
  initial for (lane=0; lane<8; lane=lane+1) mem[lane] = 0;
  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (cycle == 24) reset <= 0;
    if (cycle == 12000) $fatal(1, "transfer timeout after %0d dirty beats", beats);
    accepted <= valid && ready;
    accepted_tag <= tag;
    accepted_data <= rdata;
    if (!reset) begin
      if (fault) $fatal(1, "coherence fault");
      main_live = 0;
      alias_live = 0;
      for (j=0; j<8; j=j+1)
        if (manager.state[j] != 0 && manager.acquire[j]) begin
          if (manager.base[j] == 32'h80002000) main_live[manager.hart[j]] = 1;
          if (manager.base[j] == 32'h80003000) alias_live[manager.hart[j]] = 1;
        end
      if (&main_live || &alias_live) $fatal(1, "two live acquisitions for one line");
      if (|(main_live & {alias_live[0],alias_live[1]})) overlap <= 1;
      for (h=0; h<2; h=h+1)
        if (auto_buffer_out_c_valid[h] && auto_buffer_out_c_ready[h] &&
            (auto_buffer_out_c_bits_opcode[h] == 5 || auto_buffer_out_c_bits_opcode[h] == 7)) begin
          if (auto_buffer_out_c_bits_address[h] == 32'h80002000) begin
            if (h != ((beats/4)%2) ||
                auto_buffer_out_c_bits_data[h] !== ((beats%4)==0 ? (beats/4)+1 : 0))
              $fatal(1, "stale value at beat %0d from hart %0d", beats, h);
            beats <= beats + 1;
          end
          if (auto_buffer_out_c_bits_address[h] == 32'h80003000) begin
            if (h != ((aliases/4)%2) ||
                auto_buffer_out_c_bits_data[h] !== ((aliases%4)==0 ? (aliases/4)+1 : 0))
              $fatal(1, "stale alias at beat %0d from hart %0d", aliases, h);
            aliases <= aliases+1;
          end
        end
      if (valid && ready && |wmask) begin
        if (address == 32'h02000000) begin
          if (wdata[31:0] !== 8 || wmask !== 16'hf || beats != 32 || aliases != 28 || !overlap)
            $fatal(1, "value %0d beats %0d aliases %0d overlap %b", wdata[31:0], beats, aliases, overlap);
          $display("PASS handoff BOOM concurrent acquisitions, %0d dirty beats, %0d alias beats, cycle %0d",
            beats, aliases, cycle);
          $finish;
        end
        if (!(word || alias_line)) $fatal(1, "unexpected write at %h", address);
        for (lane=0; lane<16; lane=lane+1)
          if (wmask[lane]) mem[row][8*lane+:8] <= wdata[8*lane+:8];
      end
    end
  end
endmodule
