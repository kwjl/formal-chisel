// Two real harts (Ibex 0, Rocket 1) execute the same RV32I/RV64I payload.
// TileLink ports are reversed. The ROM at each reset entry must pass
// a0=mhartid and a1=DTB, or the payload cannot set the expected MSIP.
module test;
  timeunit 1ns;
  timeprecision 1ps;
  bit clock = 1, reset = 0, running;
  always #5 clock = ~clock;

  wire fault, ar, rready, aw, w;
  wire [31:0] addr;
  wire [7:0] len;
  wire [3:0] id;
  wire [2:0] size;
  wire [1:0] burst;
  bit held, reading, second, gap;
  logic [31:0] base, pending_addr;
  bit [3:0] rid, pending_id;
  logic [63:0] payload;
  wire ready = !reading && held;
  wire valid = reading && !gap;
  bit [2:0] fetched;
  bit [1:0] started, jumped, dtb, stores, acks, committed;
  logic [1:0][3:0] store_source;
  integer reads = 0;

  // Full byte addresses prevent an accidental alias from reaching the code.
  // The DTB's big-endian magic reads as 0xedfe0dd0 on both little-endian CPUs.
  always_comb begin
    case ({base[31:4], second, 3'b000})
      32'h80000000: payload = 64'h00251393_02000337; // lui t1,0x2000; slli t2,a0,2
      32'h80000008: payload = 64'h0005ae03_00730333; // add t1,t1,t2; lw t3,0(a1)
      32'h80000010: payload = 64'hdd0e8e93_edfe1eb7; // li t4,0xedfe0dd0
      32'h80000018: payload = 64'h00100f13_01de1663; // bne t3,t4,spin; li t5,1
      32'h80000020: payload = 64'h0000006f_01e32023; // sw t5,0(t1); spin: j spin
      default:      payload = 64'h00000013_00000013;
    endcase
  end

  NativeSystem dut (
    .clock(clock), .reset(reset), .external_irq(1'b0), .fault(fault),
    .mem_axi4_0_ar_ready(ready), .mem_axi4_0_ar_valid(ar),
    .mem_axi4_0_ar_bits_addr(addr), .mem_axi4_0_ar_bits_id(id),
    .mem_axi4_0_ar_bits_len(len), .mem_axi4_0_ar_bits_size(size),
    .mem_axi4_0_ar_bits_burst(burst),
    .mem_axi4_0_r_ready(rready), .mem_axi4_0_r_valid(valid),
    .mem_axi4_0_r_bits_id(rid), .mem_axi4_0_r_bits_resp(2'b0),
    .mem_axi4_0_r_bits_data(payload), .mem_axi4_0_r_bits_last(second),
    .mem_axi4_0_aw_ready(1'b0), .mem_axi4_0_w_ready(1'b0),
    .mem_axi4_0_aw_valid(aw), .mem_axi4_0_w_valid(w),
    .mem_axi4_0_b_valid(1'b0), .mem_axi4_0_b_bits_id(4'b0), .mem_axi4_0_b_bits_resp(2'b0)
  );

  initial begin
    if ($bits(dut.msip) != 2) $fatal(1, "expected two harts");
    // Drive an actual edge for the gated Ibex asynchronous reset.
    @(negedge clock);
    reset = 1;
    repeat (24) @(negedge clock);
    reset = 0;
    running = 1;
    repeat (12000) @(negedge clock);
    $fatal(1, "timeout: ROM=%b RAM=%b DTB=%b stores=%b acks=%b MSIP=%b reads=%0d",
           started, jumped, dtb, stores, acks, dut.msip, reads);
  end

  // Stall every AR request for a cycle, then insert a gap before each R
  // beat. Once RVALID is asserted keep the payload stable until accepted.
  always @(posedge clock) if (running) begin
    if (fault || aw || w) $fatal(1, "unexpected fault or AXI write");
    if (held && (!ar || addr !== pending_addr || id !== pending_id)) $fatal(1, "AR changed during stall");
    if (ar) begin
      if (addr[3:0] != 0 || addr[31:12] != 20'h80000 ||
          len != 1 || size != 3 || burst != 1)
        $fatal(1, "invalid AXI request at %h", addr);
      if (!ready) begin
        held <= 1;
        pending_addr <= addr;
        pending_id <= id;
      end else begin
        held <= 0;
        base <= addr;
        rid <= id;
        reading <= 1;
        gap <= 1;
        second <= 0;
        reads <= reads + 1;
      end
    end
    if (gap) gap <= 0;
    if (valid && rready) begin
      if (second && base <= 32'h80000020) fetched[base[5:4]] <= 1;
      reading <= !second;
      gap <= !second;
      second <= !second;
    end
  end

  // Attribute each fetch, store and acknowledgement to the actual master
  // before the shared manager. Only a hart's own CLINT word may be written.
  for (genvar h = 0; h < 2; h++) begin : hart
    localparam integer S = 1 - h;
    localparam [31:0] ENTRY = h == 0 ? 32'h10080 : 32'h10000;
    localparam [31:0] MSIP = 32'h02000000 + 4*h;
    wire [31:0] a = dut.auto_buffer_out_a_bits_address[S];
    wire [2:0] op = dut.auto_buffer_out_a_bits_opcode[S];
    always @(posedge clock) if (running) begin
      if (dut.auto_buffer_out_a_valid[S] && dut.auto_buffer_out_a_ready[S]) begin
        if (!started[h] && (a !== ENTRY || op != 4))
          $fatal(1, "hart %0d unexpected reset access %h", h, a);
        started[h] <= 1;
        if (a == 32'h80000000 && op == 4) jumped[h] <= 1;
        if (a == 32'h00010100 && op == 4) dtb[h] <= 1;
        if (op == 0 || op == 1) begin
          if (!jumped[h] || !dtb[h] || stores[h] || a !== MSIP ||
              dut.auto_buffer_out_a_bits_size[S] != 2 ||
              dut.auto_buffer_out_a_bits_mask[S] !== (16'hf << (4*h)) ||
              dut.auto_buffer_out_a_bits_data[S][32*h+:32] !== 32'd1)
            $fatal(1, "hart %0d wrong store at %h", h, a);
          stores[h] <= 1;
          store_source[h] <= dut.auto_buffer_out_a_bits_source[S];
        end
      end
      if (dut.auto_buffer_out_d_valid[S] && dut.auto_buffer_out_d_ready[S]) begin
        if (dut.auto_buffer_out_d_bits_denied[S] || dut.auto_buffer_out_d_bits_corrupt[S])
          $fatal(1, "hart %0d failed TileLink operation", h);
        if (dut.auto_buffer_out_d_bits_opcode[S] == 0) begin
          if (!committed[h] || acks[h] || dut.auto_buffer_out_d_bits_source[S] !== store_source[h])
            $fatal(1, "hart %0d unexpected AccessAck", h);
          acks[h] <= 1;
        end
      end
      if (dut.valid && dut.ready && dut.address == MSIP) begin
        if (!stores[h] || committed[h] || dut.wmask !== (16'hf << (4*h)) ||
            dut.wdata[32*h+:32] !== 32'd1)
          $fatal(1, "MSIP %0d routed incorrectly", h);
        committed[h] <= 1;
      end
    end
  end

  always @(posedge clock) if (running) begin
    if (dut.valid && dut.ready && dut.error) $fatal(1, "platform error at %h", dut.address);
    if (dut.msip !== committed) $fatal(1, "MSIP mismatch %b vs %b", dut.msip, committed);
    if (&acks) begin
      if (!(&fetched && &dut.msip)) $fatal(1, "incomplete payload or interrupt state");
      $display("PASS Ibex + Rocket boot, reversed ports, DTB, both MSIP and %0d stalled AXI reads", reads);
      $finish;
    end
  end
endmodule
