// Boot real CVA6 through its AXI4 adapter, TileLink manager and platform.
// Check both sides of the interconnect, including an upper-lane RAM store.
module test;
  timeunit 1ns;
  timeprecision 1ps;
  bit clock = 1, reset, running;
  always #5 clock = ~clock;

  wire fault, ar, rready, aw, w, wlast, bready;
  wire [31:0] araddr, awaddr;
  wire [7:0] wstrb;
  wire [63:0] wdata;
  bit held, reading, second, gap;
  bit first_w, accepted_aw, accepted_w, wrote, loaded;
  bit started, jumped, dtb, fetching, overlapped;
  bit [3:0] fetched;
  bit [1:0] stores, acks;
  logic [31:0] base, scratch, pending_addr;
  bit [3:0] rid, bid, pending_id;
  logic [63:0] payload;
  wire arready = !reading && held;
  wire rvalid = reading && !gap;
  wire awready = first_w && !accepted_aw;
  wire wready = !first_w || (accepted_aw && !accepted_w);
  wire bvalid = accepted_w && !wrote;

  // The ROM must pass a0=mhartid and a1=DTB. Compare the DTB magic,
  // store it to CVA6's uncached host window, fence, read it back and
  // compare again. Only then signal success via the hart's own MSIP.
  always_comb begin
    case ({base[31:4], second, 3'b000})
      32'h80000000: payload = 64'h00251393_02000337; // lui t1,0x2000; slli t2,a0,2
      32'h80000008: payload = 64'h0005ae03_00730333; // add t1,t1,t2; lw t3,0(a1)
      32'h80000010: payload = 64'hdd0e8e93_edfe1eb7; // li t4,0xedfe0dd0
      32'h80000018: payload = 64'h00001297_03de1063; // bne t3,t4,spin; auipc t0,1
      32'h80000020: payload = 64'h0ff0000f_ffd2a823; // sw t4,-16(t0); fence
      32'h80000028: payload = 64'h01de1663_ff02ae03; // lw t3,-16(t0); bne t3,t4,spin
      32'h80000030: payload = 64'h01e32023_00100f13; // li t5,1; sw t5,0(t1)
      32'h80000038: payload = 64'h00000013_0000006f; // spin: j spin
      32'h80001008: payload = {scratch, 32'b0};
      default:      payload = 64'h00000013_00000013;
    endcase
  end

  NativeSystem dut (
    .clock(clock), .reset(reset), .external_irq(1'b0), .fault(fault),
    .mem_axi4_0_ar_ready(arready), .mem_axi4_0_ar_valid(ar), .mem_axi4_0_ar_bits_addr(araddr),
    .mem_axi4_0_r_ready(rready), .mem_axi4_0_r_valid(rvalid),
    .mem_axi4_0_r_bits_id(rid), .mem_axi4_0_r_bits_resp(2'b0),
    .mem_axi4_0_r_bits_data(payload), .mem_axi4_0_r_bits_last(second),
    .mem_axi4_0_aw_ready(awready), .mem_axi4_0_aw_valid(aw), .mem_axi4_0_aw_bits_addr(awaddr),
    .mem_axi4_0_w_ready(wready), .mem_axi4_0_w_valid(w),
    .mem_axi4_0_w_bits_data(wdata), .mem_axi4_0_w_bits_strb(wstrb), .mem_axi4_0_w_bits_last(wlast),
    .mem_axi4_0_b_ready(bready), .mem_axi4_0_b_valid(bvalid),
    .mem_axi4_0_b_bits_id(bid), .mem_axi4_0_b_bits_resp(2'b0)
  );

  initial begin
    @(negedge clock);
    reset = 1;
    repeat (24) @(negedge clock);
    reset = 0;
    running = 1;
    repeat (12000) @(negedge clock);
    $fatal(1, "timeout ROM=%b RAM=%b DTB=%b fetched=%b wrote=%b loaded=%b stores=%d acks=%d MSIP=%b",
           started, jumped, dtb, fetched, wrote, loaded, stores, acks, dut.msip);
  end

  // Stall the external AR and each R beat. Accept W before AW and delay
  // the second W until AW has transferred. This memory only allows the
  // one expected masked store to 0x8000100c.
  always @(posedge clock) if (running) begin
    if (held && (!ar || araddr !== pending_addr || dut.mem_axi4_0_ar_bits_id !== pending_id)) $fatal(1, "AR changed during stall");
    if (ar) begin
      if (araddr[3:0] != 0 ||
          dut.mem_axi4_0_ar_bits_len != 1 || dut.mem_axi4_0_ar_bits_size != 3 ||
          dut.mem_axi4_0_ar_bits_burst != 1 ||
          (araddr[31:12] != 20'h80000 && !(araddr == 32'h80001000 && wrote)))
        $fatal(1, "unexpected AXI read at %h", araddr);
      held <= !arready;
      pending_addr <= araddr;
      pending_id <= dut.mem_axi4_0_ar_bits_id;
      if (arready) begin
        base <= araddr;
        rid <= dut.mem_axi4_0_ar_bits_id;
        reading <= 1;
        gap <= 1;
        second <= 0;
      end
    end
    if (gap) gap <= 0;
    if (rvalid && rready) begin
      if (second && base <= 32'h80000030) fetched[base[5:4]] <= 1;
      if (second && base == 32'h80001000) loaded <= 1;
      reading <= !second;
      gap <= !second;
      second <= !second;
    end
    if (aw) begin
      if (accepted_aw || awaddr != 32'h80001000 ||
          dut.mem_axi4_0_aw_bits_len != 1 || dut.mem_axi4_0_aw_bits_size != 3 ||
          dut.mem_axi4_0_aw_bits_burst != 1)
        $fatal(1, "unexpected AXI write at %h", awaddr);
      if (awready) begin
        accepted_aw <= 1;
        bid <= dut.mem_axi4_0_aw_bits_id;
      end
    end
    if (w) begin
      if (accepted_w || wlast !== first_w || wstrb !== (first_w ? 8'hf0 : 8'h00) ||
          (first_w && wdata[63:32] !== 32'hedfe0dd0))
        $fatal(1, "wrong data %h or byte lanes %h", wdata, wstrb);
      if (wready) begin
        first_w <= 1;
        accepted_w <= wlast;
        if (wlast) scratch <= wdata[63:32];
      end
    end
    if (bvalid && bready) wrote <= 1;
  end

  // CVA6 uses ID 0 for its I-cache and ID 1 for its data port. Require
  // the scratch store to be accepted while a fetch burst is outstanding.
  always @(posedge clock) if (running) begin
    if (fault || (dut.valid && dut.ready && dut.error)) $fatal(1, "fault at %h", dut.address);
    if (dut.tile_0.io_axi_arvalid && dut.tile_0.io_axi_arready) begin
      if (!started && dut.tile_0.io_axi_araddr != 64'h10000) $fatal(1, "bad reset entry");
      started <= 1;
      if (dut.tile_0.io_axi_araddr == 64'h80000000) jumped <= 1;
      if (dut.tile_0.io_axi_araddr == 64'h10080 && dut.tile_0.io_axi_arid == 1) dtb <= 1;
      if (dut.tile_0.io_axi_arlen != 0 && dut.tile_0.io_axi_arid == 0) fetching <= 1;
    end
    if (dut.tile_0.io_axi_rvalid && dut.tile_0.io_axi_rready) begin
      if (dut.tile_0.io_axi_rresp != 0) $fatal(1, "failed CPU AXI read");
      if (dut.tile_0.io_axi_rlast && dut.tile_0.io_axi_rid == 0) fetching <= 0;
    end
    if (dut.tile_0.io_axi_awvalid && dut.tile_0.io_axi_awready) begin
      if (!dtb || stores >= 2 || dut.tile_0.io_axi_awid != 1 ||
          dut.tile_0.io_axi_awaddr != (stores == 0 ? 64'h8000100c : 64'h02000000))
        $fatal(1, "unexpected CPU write to %h", dut.tile_0.io_axi_awaddr);
      if (stores == 0 && fetching) overlapped <= 1;
      stores <= stores + 1;
    end
    if (dut.tile_0.io_axi_bvalid && dut.tile_0.io_axi_bready) begin
      if (acks >= stores || dut.tile_0.io_axi_bresp != 0 || dut.tile_0.io_axi_bid != 1)
        $fatal(1, "bad CPU write response");
      acks <= acks + 1;
    end
    if (acks == 2) begin
      if (!(started && jumped && dtb && overlapped && &fetched && wrote && loaded && dut.msip[0]))
        $fatal(1, "incomplete boot");
      $display("PASS CVA6 AXI4 boot, DTB, overlapping fetch/store, stalled RAM readback and MSIP");
      $finish;
    end
  end
endmodule
