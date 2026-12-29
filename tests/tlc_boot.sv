// The ROM dispatches both RV32 and RV64 harts to this program. Hart 0
// modifies the last word of its own code line without evicting it. Hart 1
// reads that word after MSIP synchronization. Its only path to success is
// to observe data returned by a probe, not the stale value in DRAM.
module test;
  timeunit 1ns;
  timeprecision 1ps;
  bit clock = 1, reset, running;
  always #5 clock = ~clock;
  wire fault, ar, rready, aw, w, wlast, bready;
  wire [31:0] araddr, awaddr;
  wire [7:0] wstrb;
  wire [63:0] wdata;
  bit reading, second, writing, response;
  bit [4:0] index_r, index_w;
  bit [3:0] rid, bid, written;
  bit [63:0] mem [0:31];
  integer cycle = 0;
  wire arready = !reading && cycle[1];
  wire rvalid = reading && cycle[0];
  wire awready = !writing && !response && cycle[1];
  wire wready = writing && cycle[0];

  NativeSystem dut (
    .clock(clock), .reset(reset), .external_irq(1'b0), .fault(fault),
    .mem_axi4_0_ar_ready(arready), .mem_axi4_0_ar_valid(ar), .mem_axi4_0_ar_bits_addr(araddr),
    .mem_axi4_0_r_ready(rready), .mem_axi4_0_r_valid(rvalid),
    .mem_axi4_0_r_bits_id(rid), .mem_axi4_0_r_bits_resp(2'b0),
    .mem_axi4_0_r_bits_data(mem[index_r]), .mem_axi4_0_r_bits_last(second),
    .mem_axi4_0_aw_ready(awready), .mem_axi4_0_aw_valid(aw), .mem_axi4_0_aw_bits_addr(awaddr),
    .mem_axi4_0_w_ready(wready), .mem_axi4_0_w_valid(w),
    .mem_axi4_0_w_bits_data(wdata), .mem_axi4_0_w_bits_strb(wstrb), .mem_axi4_0_w_bits_last(wlast),
    .mem_axi4_0_b_ready(bready), .mem_axi4_0_b_valid(response),
    .mem_axi4_0_b_bits_id(bid), .mem_axi4_0_b_bits_resp(2'b0)
  );

  // Hart 0 is on slot 1 in both test products. Hart 1 is either a second
  // coherent Ibex or an AXI4 CVA6. The third hart parks at the entry.
  localparam integer READER = $bits(dut.msip) == 2 ? 0 : 2;
  integer dirty = 0, writes = 0;
  bit probe, grant, ack, signaled, fetched;
  initial begin
    for (int i = 0; i < 32; i++) mem[i] = 64'h00000013_00000013;
    mem[0] = 64'h00100313_020002b7;  // lui t0,0x2000; li t1,1
    mem[1] = 64'h06650a63_02050c63;  // beqz a0,writer; beq a0,t1,reader
    mem[2] = 64'h00000013_0000006f;  // park
    mem[8] = 64'h0002ae03_00000397;  // writer: auipc t2,0; poll: lw t3,0(t0)
    mem[9] = 64'h12300e93_fe0e0ee3;  // beqz t3,poll; li t4,0x123
    mem[10] = 64'h0ff0000f_03d3ae23; // sw t4,60(t2); fence
    mem[11] = 64'h0000006f_0062a223; // sw t1,4(t0); spin
    mem[16] = 64'h0062a023_00000397; // reader: auipc t2,0; sw t1,0(t0)
    mem[17] = 64'hfe0e0ee3_0042ae03; // poll: lw t3,4(t0); beqz t3,poll
    mem[18] = 64'hffc3ae83_0ff0000f; // fence; lw t4,-4(t2)
    mem[19] = 64'h01ee9463_12300f13; // li t5,0x123; bne t4,t5,spin
    mem[20] = 64'h0000006f_0002a023; // sw zero,0(t0); spin
    @(negedge clock);
    reset = 1;
    repeat (24) @(negedge clock);
    reset = 0;
    running = 1;
    repeat (24000) @(negedge clock);
    $fatal(1, "timeout MSIP=%b probe=%b dirty=%0d writes=%0d fetched=%b",
           dut.msip, probe, dirty, writes, fetched);
  end

  always @(posedge clock) if (running) begin
    cycle <= cycle + 1;
    if (fault || (dut.valid && dut.ready && dut.error)) $fatal(1, "platform fault at %h", dut.address);
    if (ar && arready) begin
      if (araddr[31:8] != 24'h800000 || araddr[3:0] != 0) $fatal(1, "bad read %h", araddr);
      index_r <= araddr[7:3];
      rid <= dut.mem_axi4_0_ar_bits_id;
      reading <= 1;
      second <= 0;
    end
    if (rvalid && rready) begin
      index_r <= index_r + 1'b1;
      reading <= !second;
      second <= 1;
    end
    if (aw && awready) begin
      if (awaddr[31:6] != 26'h2000001 || awaddr[3:0] != 0 || written[awaddr[5:4]])
        $fatal(1, "duplicate or invalid writeback %h", awaddr);
      written[awaddr[5:4]] <= 1;
      bid <= dut.mem_axi4_0_aw_bits_id;
      index_w <= awaddr[7:3];
      writing <= 1;
    end
    if (w && wready) begin
      if (wstrb !== 8'hff || wlast !== index_w[0]) $fatal(1, "bad writeback");
      if (wdata !== (index_w == 15 ? 64'h00000123_00000013 : mem[index_w]))
        $fatal(1, "wrong writeback beat %d: %h", writes, wdata);
      writes <= writes + 1;
      mem[index_w] <= wdata;
      index_w <= index_w + 1'b1;
      writing <= !wlast;
      response <= wlast;
    end
    if (response && bready) response <= 0;

    if (dut.msip[1:0] == 2'b11) signaled <= 1;
    if (dut.auto_buffer_out_d_valid[1] && dut.auto_buffer_out_d_ready[1] &&
        dut.auto_buffer_out_d_bits_opcode[1] == 5) grant <= 1;
    if (dut.auto_buffer_out_e_valid[1] && dut.auto_buffer_out_e_ready[1] && grant) ack <= 1;
    if (dut.auto_buffer_out_b_valid[1] && dut.auto_buffer_out_b_ready[1]) begin
      if (dut.auto_buffer_out_b_bits_source[1] != 1) $fatal(1, "incorrect probe source");
      if (dut.auto_buffer_out_b_bits_address[1] == 32'h80000040 && signaled) probe <= 1;
    end
    if (dut.auto_buffer_out_c_valid[1] && dut.auto_buffer_out_c_ready[1] &&
        dut.auto_buffer_out_c_bits_opcode[1] == 5) begin
      if (!probe || dut.auto_buffer_out_c_bits_source[1] != 1 ||
          dut.auto_buffer_out_c_bits_param[1] != 1 ||
          dut.auto_buffer_out_c_bits_address[1] != 32'h80000040)
        $fatal(1, "incorrect ProbeAckData");
      dirty <= dirty + 1;
    end
    if (dut.auto_buffer_out_d_valid[READER] && dut.auto_buffer_out_d_ready[READER] &&
        dut.auto_buffer_out_d_bits_data[READER][127:96] == 32'h123 && writes == 8) fetched <= 1;
    if (signaled && dut.msip[1:0] == 2'b10) begin
      if (!ack || !probe || !fetched || dirty != 4 || writes != 8) $fatal(1, "incomplete dirty handoff");
      $display("PASS TL-C dirty handoff to hart 1, %0d harts, four ProbeAckData beats, %0d cycles",
               $bits(dut.msip), cycle);
      $finish;
    end
  end
endmodule
