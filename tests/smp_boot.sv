// Two real CVA6 harts execute the RV64A program assembled in smp_boot.py.
// The RAM tracks reads and writes by external ID. AW orders W data, while
// R and B return independently and can overtake earlier transactions.
module test;
  timeunit 1ns;
  timeprecision 1ps;
  bit clock = 1, reset, running;
  always #5 clock = ~clock;
  localparam int BASE = 'h2000 / 8;
  localparam logic [63:0] COUNTER = 64'h80002140;
  bit [63:0] mem [0:2047];
  integer cycle = 0, peak = 0;

  // Seed zero selects the fixed latency regression. Otherwise advance one
  // reproducible LCG step per cycle and use separate bits for each channel.
  bit [31:0] seed, rng;
  always @(posedge clock)
    rng <= running ? 32'd1664525 * rng + 32'd1013904223 : seed;

  wire fault, ar, rready, aw, w, wlast, bready;
  wire [31:0] araddr, awaddr;
  wire [3:0] arid, awid;
  wire [7:0] wstrb;
  wire [63:0] wdata;
  bit [15:0] reads, writes, pending_b, second;
  bit [127:0] snapshot [0:15];
  integer r_due [0:15], b_due [0:15];
  bit [3:0] aw_ids [0:15];
  bit [10:0] aw_index [0:15];
  bit [4:0] head, tail;
  bit [3:0] rid, bid;
  bit wsecond, rvalid, bvalid;
  wire arready = running && (seed == 0 ? cycle[1:0] != 0 : rng[21:20] == 0);
  wire awready = running && (seed == 0 ? cycle[2:1] != 0 : rng[23:22] == 0);
  wire wready = running && head != tail && (seed == 0 ? cycle[0] : rng[31:30] == 0);
  wire [10:0] windex = aw_index[head[3:0]] + 11'(wsecond);
  wire [63:0] rdata = second[rid] ? snapshot[rid][127:64] : snapshot[rid][63:0];

  NativeSystem dut (
    .clock(clock), .reset(reset), .external_irq(1'b0), .fault(fault),
    .mem_axi4_0_ar_ready(arready), .mem_axi4_0_ar_valid(ar),
    .mem_axi4_0_ar_bits_addr(araddr), .mem_axi4_0_ar_bits_id(arid),
    .mem_axi4_0_r_ready(rready), .mem_axi4_0_r_valid(rvalid),
    .mem_axi4_0_r_bits_id(rid), .mem_axi4_0_r_bits_resp(2'b0),
    .mem_axi4_0_r_bits_data(rdata), .mem_axi4_0_r_bits_last(second[rid]),
    .mem_axi4_0_aw_ready(awready), .mem_axi4_0_aw_valid(aw),
    .mem_axi4_0_aw_bits_addr(awaddr), .mem_axi4_0_aw_bits_id(awid),
    .mem_axi4_0_w_ready(wready), .mem_axi4_0_w_valid(w),
    .mem_axi4_0_w_bits_data(wdata), .mem_axi4_0_w_bits_strb(wstrb), .mem_axi4_0_w_bits_last(wlast),
    .mem_axi4_0_b_ready(bready), .mem_axi4_0_b_valid(bvalid),
    .mem_axi4_0_b_bits_id(bid), .mem_axi4_0_b_bits_resp(2'b0)
  );

  always @(posedge clock) if (running) begin
    cycle <= cycle + 1;
    if (fault) $fatal(1, "system fault at cycle %0d", cycle);
    if ($countones(reads) + $countones(writes) > peak)
      peak <= $countones(reads) + $countones(writes);
    if (ar && arready) begin
      if (araddr[31:14] != 18'h20000 || araddr[3:0] != 0 || reads[arid] ||
          dut.mem_axi4_0_ar_bits_len != 1 || dut.mem_axi4_0_ar_bits_size != 3 ||
          dut.mem_axi4_0_ar_bits_burst != 1 || dut.mem_axi4_0_ar_bits_lock)
        $fatal(1, "bad AR id=%0d addr=%h", arid, araddr);
      reads[arid] <= 1;
      second[arid] <= 0;
      snapshot[arid] <= {mem[araddr[13:3]+1], mem[araddr[13:3]]};
      r_due[arid] <= cycle + (seed == 0 ? (arid == 0 ? 28 : 8) : int'(rng[17:12]));
    end
    if (aw && awready) begin
      if (awaddr[31:14] != 18'h20000 || awaddr[3:0] != 0 || writes[awid] ||
          dut.mem_axi4_0_aw_bits_len != 1 || dut.mem_axi4_0_aw_bits_size != 3 ||
          dut.mem_axi4_0_aw_bits_burst != 1 || dut.mem_axi4_0_aw_bits_lock)
        $fatal(1, "bad AW id=%0d addr=%h", awid, awaddr);
      writes[awid] <= 1;
      aw_ids[tail[3:0]] <= awid;
      aw_index[tail[3:0]] <= awaddr[13:3];
      tail <= tail + 1'b1;
    end
    if (w && wready) begin
      if (wlast !== wsecond) $fatal(1, "incorrect WLAST at %h", windex);
      for (int byte_idx = 0; byte_idx < 8; byte_idx++)
        if (wstrb[byte_idx]) mem[windex][byte_idx*8+:8] <= wdata[byte_idx*8+:8];
      wsecond <= !wsecond;
      if (wlast) begin
        head <= head + 1'b1;
        pending_b[aw_ids[head[3:0]]] <= 1;
        b_due[aw_ids[head[3:0]]] <= cycle + (seed == 0 ? 20 : int'(rng[11:6]));
      end
    end
    if (rvalid && rready) begin
      rvalid <= 0;
      second[rid] <= 1;
      if (second[rid]) reads[rid] <= 0;
    end
    if (bvalid && bready) begin
      bvalid <= 0;
      pending_b[bid] <= 0;
      writes[bid] <= 0;
    end
    for (int id = 0; id < 16; id++) begin
      if (!rvalid && reads[id] && cycle >= r_due[id]) begin
        rid <= 4'(id);
        rvalid <= 1;
      end
      if (!bvalid && pending_b[id] && cycle >= b_due[id]) begin
        bid <= 4'(id);
        bvalid <= 1;
      end
    end
  end

  // Atomic loads and AMO readbacks use the CPU's dedicated ID 3. Track
  // each hart independently so simultaneous returns cannot mask duplicates.
  wire [1:0] issued = {dut.tile_1.io_axi_awvalid && dut.tile_1.io_axi_awready,
                       dut.tile_0.io_axi_awvalid && dut.tile_0.io_axi_awready};
  wire [1:0][63:0] target = {dut.tile_1.io_axi_awaddr, dut.tile_0.io_axi_awaddr};
  wire [1:0][5:0] atop = {dut.tile_1.io_axi_awatop, dut.tile_0.io_axi_awatop};
  wire [1:0] returned = {dut.tile_1.io_axi_rvalid && dut.tile_1.io_axi_rready && dut.tile_1.io_axi_rid == 3,
                         dut.tile_0.io_axi_rvalid && dut.tile_0.io_axi_rready && dut.tile_0.io_axi_rid == 3};
  wire [1:0][63:0] result = {dut.tile_1.io_axi_rdata, dut.tile_0.io_axi_rdata};
  bit [1:0] incrementing;
  bit [1:0][15:0] seen;
  bit contended, invalidated;
  integer fills = 0, lr = 0, sc = 0, amo = 0;
  integer peer_lr = 0, peer_sc = 0;

  always @(posedge clock) if (running) begin
    if (dut.tile_0.io_axi_arvalid && dut.tile_0.io_axi_arready) begin
      if (dut.tile_0.io_axi_arlock) lr <= lr + 1;
      if (dut.tile_0.io_axi_araddr[31:6] == 26'h2000080 &&
          dut.tile_0.io_axi_arid == 1 && dut.tile_0.io_axi_arlen != 0) fills <= fills + 1;
    end
    if (dut.tile_0.io_inv_valid && dut.tile_0.io_inv_ready &&
        dut.tile_0.io_inv_address[31:6] == 26'h2000080) invalidated <= 1;
    if (issued[0] && dut.tile_0.io_axi_awlock) sc <= sc + 1;
    if (dut.tile_1.io_axi_arvalid && dut.tile_1.io_axi_arready && dut.tile_1.io_axi_arlock)
      peer_lr <= peer_lr + 1;
    if (issued[1] && dut.tile_1.io_axi_awlock) peer_sc <= peer_sc + 1;
    if (issued[0] && atop[0] != 0) amo <= amo + 1;
    if (&incrementing) contended <= 1;
    for (int h = 0; h < 2; h++) begin
      if (issued[h] && target[h] == COUNTER) begin
        if (atop[h] != 6'h20 || incrementing[h]) $fatal(1, "invalid AMOADD.D from hart %0d", h);
        incrementing[h] <= 1;
      end
      if (returned[h] && incrementing[h]) begin
        if (result[h] >= 16 || seen[h][result[h][3:0]])
          $fatal(1, "hart %0d received invalid AMOADD.D old value %h", h, result[h]);
        seen[h][result[h][3:0]] <= 1;
        incrementing[h] <= 0;
      end
    end
    if (mem[BASE+56] > 1 || mem[BASE+64] > 1)
      $fatal(1, "RV64A check failed at PC offsets %h/%h, LR=%0d SC=%0d AMO=%0d",
             mem[BASE+56], mem[BASE+64], lr, sc, amo);
    if (mem[BASE+56] == 1 && mem[BASE+64] == 1) begin
      if (!invalidated || fills < 2 || lr != 6 || sc != 6 || peer_lr != 4 || peer_sc != 4 ||
          amo != 27 || !contended || peak < 2)
        $fatal(1, "coverage inv=%b fills=%0d LR=%0d/%0d SC=%0d/%0d AMO=%0d race=%b peak=%0d",
               invalidated, fills, lr, peer_lr, sc, peer_sc, amo, contended, peak);
      if ($countones(seen[0]) != 8 || $countones(seen[1]) != 8 || (seen[0] | seen[1]) != 16'hffff)
        $fatal(1, "lost or repeated global atomic return values %h", seen);
      if (mem[BASE+7] != 42 || mem[BASE+9] != 1 || mem[BASE+16] != 64'h00000001_1234abcd ||
          mem[BASE+24] != 64'h0000000d_1234abcd || mem[BASE+33] != 13 ||
          mem[BASE+40] != 16 || mem[BASE+48] != 2) $fatal(1, "incorrect final RAM state");
      $display("PASS CVA6 SMP, cache invalidation, 9 AMO.W/D operations, LR/SC.W/D success and interference, 16 contended increments, peak %0d outstanding AXI bursts, %0d cycles, seed %0d", peak, cycle, seed);
      $finish;
    end
  end

  initial begin
    // PAYLOAD
    mem[BASE+16] = 64'h1234abcd;
    mem[BASE+24] = 64'h1234abcd;
    @(negedge clock);
    reset = 1;
    repeat (24) @(negedge clock);
    reset = 0;
    running = 1;
    repeat (100000) @(negedge clock);
    $fatal(1, "timeout MSIP=%b fills=%0d LR=%0d SC=%0d AMO=%0d seen=%h reads=%h writes=%h",
           dut.msip, fills, lr, sc, amo, seen, reads, writes);
  end
endmodule
