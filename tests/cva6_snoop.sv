// Exercise the actual CVA6 controller, tag RAM, write buffer and AXI adapter.
// The environment can hold back R and B independently of a fabric snoop.
module test;
  import ariane_pkg::*;
  localparam logic [31:0] X = 32'h80002000;
  bit clk, rst_n, inv_valid;
  logic [31:0] inv_addr;
  wire inv_ready, empty;
  dcache_req_i_t [2:0] req;
  dcache_req_o_t [2:0] rsp;
  amo_req_t amo;
  amo_resp_t result;
  ariane_axi::req_t axi;
  ariane_axi::resp_t bus;

  wt_cache_subsystem dut (
    .clk_i(clk), .rst_ni(rst_n),
    .fc_inv_valid(inv_valid), .fc_inv_ready(inv_ready), .fc_inv_address(inv_addr),
    .icache_en_i(1'b0), .icache_flush_i(1'b0), .icache_areq_i('0), .icache_dreq_i('0),
    .dcache_enable_i(1'b1), .dcache_flush_i(1'b0),
    .dcache_amo_req_i(amo), .dcache_amo_resp_o(result),
    .dcache_req_ports_i(req), .dcache_req_ports_o(rsp),
    .wbuffer_empty_o(empty), .axi_req_o(axi), .axi_resp_i(bus)
  );
  always #5 clk = !clk;
  initial #50000 $fatal(1, "CVA6 timeout, read=%h write=%h amo=%h", req[1], req[2], amo);

  task automatic snoop(input logic [31:0] addr);
    inv_addr = addr;
    inv_valid = 1;
    for (int j = 0; j < 4; j++) begin
      @(posedge clk);
      if (inv_ready !== (j == 3) || !dut.i_wt_dcache.wr_cl_vld ||
          dut.i_wt_dcache.wr_cl_idx !== {addr[11:6], j[1:0]} ||
          dut.i_wt_dcache.wr_cl_we !== '1 || dut.i_wt_dcache.wr_vld_bits !== '0)
        $fatal(1, "incomplete or stalled snoop addr=%h sector=%d", addr, j);
    end
    @(negedge clk);
    inv_valid = 0;
  endtask

  task automatic read_beat(input logic [3:0] id, input logic [63:0] data, input bit last);
    bus.r_valid = 1;
    bus.r.id = id;
    bus.r.last = last;
    bus.r.data = data;
    do @(posedge clk); while (!axi.r_ready);
    @(negedge clk);
    bus.r_valid = 0;
  endtask

  // All reads address the first word of a 16-byte sector.
  task automatic load(input logic [31:0] addr, input bit hit,
                      input logic [63:0] data, input logic [31:0] probe = 0,
                      input bit on_ack = 0);
    req[1].address_index = addr[11:0];
    req[1].address_tag = DCACHE_TAG_WIDTH'(addr[31:12]);
    req[1].data_size = 3;
    req[1].data_be = '1;
    req[1].data_req = 1;
    do @(posedge clk); while (!rsp[1].data_gnt);
    @(negedge clk);
    req[1].data_req = 0;
    req[1].tag_valid = 1;
    @(posedge clk);
    if (rsp[1].data_rvalid !== hit) $fatal(1, "addr=%h expected hit=%b", addr, hit);
    if (!hit) begin
      @(negedge clk);
      req[1].tag_valid = 0;
      bus.ar_ready = 1;
      do @(posedge clk); while (!axi.ar_valid);
      if (axi.ar.addr !== {32'b0,addr} || axi.ar.id != 1 || axi.ar.len != 1 || axi.ar.size != 3)
        $fatal(1, "unexpected cache refill %h", axi.ar);
      @(negedge clk);
      bus.ar_ready = 0;
      read_beat(1, data, 0);
      if (probe != 0 && !on_ack) snoop(probe);
      read_beat(1, ~data, 1);
      if (on_ack) begin
        inv_addr = probe;
        inv_valid = 1;
      end
      do @(posedge clk); while (!rsp[1].data_rvalid);
      if (on_ack && (inv_ready || dut.i_wt_dcache.wr_cl_we !== '0))
        $fatal(1, "colliding refill installed on the first snoop cycle");
    end
    if (rsp[1].data_rdata !== data)
      $fatal(1, "addr=%h got=%h expected=%h", addr, rsp[1].data_rdata, data);
    @(negedge clk);
    req[1] = '0;
    if (on_ack) snoop(probe);
  endtask

  task automatic accept_write(input logic [3:0] id, input logic [5:0] atop, input bit sc);
    bus.aw_ready = 1;
    bus.w_ready = 1;
    do @(posedge clk); while (!axi.aw_valid);
    if (axi.aw.id != id || axi.aw.atop != atop || axi.aw.lock != sc || !axi.w_valid ||
        !axi.w.last || axi.w.strb != (sc ? 8'hf0 : 8'hff))
      $fatal(1, "unexpected AW/W %h %h", axi.aw, axi.w);
    @(negedge clk);
    bus.aw_ready = 0;
    bus.w_ready = 0;
  endtask

  task automatic respond(input logic [3:0] id, input bit exclusive_success);
    bus.b.id = id;
    bus.b.resp = exclusive_success ? axi_pkg::RESP_EXOKAY : axi_pkg::RESP_OKAY;
    bus.b_valid = 1;
    do @(posedge clk); while (!axi.b_ready);
    @(negedge clk);
    bus.b_valid = 0;
  endtask

  task automatic wait_amo(input logic [63:0] expected);
    do @(posedge clk); while (!result.ack);
    if (result.result !== expected) $fatal(1, "AMO returned %h expected %h", result.result, expected);
    @(negedge clk);
    amo = '0;
    repeat (3) @(negedge clk);
  endtask

  initial begin
    req = '0;
    amo = '0;
    bus = '0;
    repeat (4) @(negedge clk);
    rst_n = 1;
    repeat (270) @(negedge clk); // reset sweeps all 256 cache sets

    for (int i = 0; i < 5; i++) begin
      load(X + 16*i, 0, 64'(10+i));
      load(X + 16*i, 1, 64'(10+i));
    end
    snoop(X+48);
    // A second snoop can already be pending. Even a sustained stream must
    // leave a two-cycle window for a local hit at an unrelated address.
    inv_addr = X+128;
    inv_valid = 1;
    load(X+64, 1, 14);
    snoop(X+128);
    for (int i = 0; i < 4; i++) begin
      load(X + 16*i, 0, 64'(20+i));
      load(X + 16*i, 1, 64'(20+i));
    end

    // A split refill may finish after the remote writer has permission.
    // Its original reader can retire but no subsequent hit may see that data.
    load(X+128, 0, 31, X+144);
    load(X+128, 0, 32);
    load(X+128, 1, 32);
    load(X+192, 0, 33, X+144);
    load(X+192, 1, 33);
    load(X+256, 0, 34, X+256, 1);
    load(X+256, 0, 35);
    load(X+256, 1, 35);

    // Invalidate a store hit before its delayed write-through B. A completed
    // store may not reinstall a cached way from the old hit information.
    req[2].address_index = X[11:0];
    req[2].address_tag = DCACHE_TAG_WIDTH'(X[31:12]);
    req[2].data_req = 1;
    req[2].data_we = 1;
    req[2].data_size = 3;
    req[2].data_be = '1;
    req[2].data_wdata = 40;
    do @(posedge clk); while (!rsp[2].data_gnt);
    @(negedge clk);
    req[2] = '0;
    accept_write(1, 0, 0);
    snoop(X);
    respond(1, 0);
    while (!empty) @(negedge clk);
    load(X, 0, 41);
    load(X, 1, 41);

    // The AMO result is available on R before B. An immediately following
    // SC must consume its own B, with the status in the upper word.
    amo = '{1'b1, AMO_ADD, 2'b11, {32'b0,X}, 64'd1};
    accept_write(3, 6'h20, 0);
    read_beat(3, 41, 1);
    wait_amo(41);
    amo = '{1'b1, AMO_SC, 2'b10, {32'b0,X} + 4, 64'd2};
    repeat (10) begin
      @(posedge clk);
      if (axi.aw_valid || result.ack) $fatal(1, "SC issued before pending AMO B retired");
    end
    @(negedge clk);
    respond(3, 0);
    accept_write(3, 0, 1);
    repeat (6) @(negedge clk);
    respond(3, 0);
    wait_amo(1);
    amo = '{1'b1, AMO_SC, 2'b10, {32'b0,X} + 4, 64'd2};
    accept_write(3, 0, 1);
    repeat (6) @(negedge clk);
    respond(3, 1);
    wait_amo(0);

    $display("PASS CVA6 snoops, late refills, write-buffer races and AMO/SC response ordering");
    $finish;
  end
endmodule
