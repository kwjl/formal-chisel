// Drive the actual Chisel cache and width adapter at their request boundary.
// Hold W and AW independently. Check fill, hits, masked writes and faults.
module test;
  bit clock = 0, reset = 1;
  always #5 clock = ~clock;
  bit valid, arready, awready, wready, bvalid, rvalid, last;
  bit [1:0] resp;
  bit [15:0] mask;
  bit [63:0] data;
  bit [31:0] addr = 32'h80000008;
  wire [127:0] result, memdata;
  wire ready, error, request, ack, fault, device;
  wire aw, ar, w, bready, rready, wlast;
  wire [31:0] wa, ra;
  wire [63:0] wd;
  wire [7:0] strb;
  NativePlatform cache(
    .clock(clock), .reset(reset), .io_valid(valid), .io_address(addr), .io_wmask(mask),
    .io_ready(ready), .io_error(error), .io_rdata(result), .io_mem_valid(request),
    .io_mem_ready(ack), .io_mem_error(fault), .io_mem_rdata(memdata),
    .io_refill_valid(request && ack && !fault && !(|mask)), .io_refill_address(addr),
    .io_device_valid(device), .io_device_rdata(128'd17), .io_device_error(1'b0)
  );
  NativeAXI master(
    .clock(clock), .reset(reset), .io_valid(request), .io_address(addr),
    .io_wmask(mask), .io_wdata({64'd22, 64'd11}), .io_ready(ack), .io_error(fault), .io_rdata(memdata),
    .io_aw_ready(awready), .io_aw_valid(aw), .io_aw_bits_addr(wa),
    .io_w_ready(wready), .io_w_valid(w), .io_w_bits_data(wd), .io_w_bits_strb(strb), .io_w_bits_last(wlast),
    .io_b_ready(bready), .io_b_valid(bvalid), .io_b_bits_id(4'd0), .io_b_bits_resp(resp),
    .io_ar_ready(arready), .io_ar_valid(ar), .io_ar_bits_addr(ra),
    .io_r_ready(rready), .io_r_valid(rvalid), .io_r_bits_id(4'd0), .io_r_bits_resp(resp),
    .io_r_bits_last(last), .io_r_bits_data(data)
  );
  task automatic fill(input bit bad);
    begin
      arready = 1;
      #1;
      if (!ar || ready || ra != 32'h80000000) $fatal(1,"expected aligned AR");
      @(negedge clock); arready = 0;
      if (!rready || ar) $fatal(1,"AR handshake");
      data = 101; rvalid = 1; resp = bad ? 2 : 0;
      @(negedge clock); rvalid = 0; resp = 0;
      if (ready) $fatal(1,"premature response");
      @(negedge clock); data = 102; last = 1; rvalid = 1;
      #1;
      if (!ready || error != bad || result != {64'd102, 64'd101}) $fatal(1,"read beat assembly");
      @(negedge clock); rvalid = 0; last = 0;
    end
  endtask
  initial begin
    repeat (3) @(negedge clock);
    reset = 0; valid = 1;
    fill(1); // failed fills must not allocate
    fill(0);
    #1;
    if (request || !ready || result != {64'd102, 64'd101}) $fatal(1,"missing cache hit");
    mask = 16'h8203; wready = 1;
    #1;
    if (!aw || !w || wlast || strb != 3 || wd != 11) $fatal(1,"first W");
    @(negedge clock); wready = 0;
    repeat (2) @(negedge clock);
    if (!w || !wlast || strb != 8'h82 || wd != 22 || ready) $fatal(1,"stalled second W");
    wready = 1;
    @(negedge clock); wready = 0;
    if (w || bready || !aw || wa != 32'h80000000) $fatal(1,"delayed AW");
    awready = 1;
    @(negedge clock); awready = 0; bvalid = 1;
    #1;
    if (!bready || !ready || error) $fatal(1,"B response");
    @(negedge clock); bvalid = 0; mask = 0;
    fill(0); // write-through invalidated the old sector
    addr = 32'h02000000;
    #1;
    if (!device || request || result != 17 || error) $fatal(1,"MMIO decode");
    addr = 32'h90000000;
    #1;
    if (!error || device || request) $fatal(1,"unmapped access");
    addr = 32'h10000; mask = 1;
    #1;
    if (!error || request) $fatal(1,"ROM write");
    $display("PASS native cache, AXI burst stalls, errors and memory map");
    $finish;
  end
endmodule
