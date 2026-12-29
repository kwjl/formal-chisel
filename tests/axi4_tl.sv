// One uncached client and a variable-latency manager. Hold A, R and B
// independently. Complete requests in reverse source order or on A.fire.
module test #(parameter integer ID_BITS=4, DEPTH=4);
  localparam [1:0] OKAY=0, SLVERR=2, DECERR=3, FIXED=0, INCR=1, WRAP=2;
  localparam [2:0] GET=4, PUT=1;
  localparam [31:0] BASE=32'h8000_0000;
  localparam [ID_BITS-1:0] MAX_ID='1;

  bit clock=0, reset=1;
  always #5 clock = !clock;
  initial #100000 $fatal(1, "timeout");

  bit io_axi_arvalid, io_axi_awvalid, io_axi_arlock, io_axi_awlock;
  bit io_axi_wvalid, io_axi_wlast, io_axi_rready, io_axi_bready;
  bit [ID_BITS-1:0] io_axi_arid, io_axi_awid;
  bit [63:0] io_axi_araddr, io_axi_awaddr, io_axi_wdata;
  bit [7:0] io_axi_arlen, io_axi_awlen, io_axi_wstrb;
  bit [2:0] io_axi_arsize, io_axi_awsize;
  bit [1:0] io_axi_arburst, io_axi_awburst;
  wire io_axi_arready, io_axi_awready, io_axi_wready;
  wire io_axi_rvalid, io_axi_rlast, io_axi_bvalid;
  wire [ID_BITS-1:0] io_axi_rid, io_axi_bid;
  wire [63:0] io_axi_rdata;
  wire [1:0] io_axi_rresp, io_axi_bresp;

  wire [5:0] io_axi_awatop = 0;
  wire [5:0] atomic;
  wire exclusive_ok = 0;
  bit a_ready, d_valid, d_denied, d_corrupt;
  bit [2:0] d_opcode;
  bit [1:0] d_param;
  bit [3:0] d_size, d_source;
  bit [127:0] d_data;
  wire a_valid, a_corrupt, d_ready;
  wire [2:0] a_opcode, a_param;
  wire [3:0] a_size, a_source;
  wire [31:0] a_address;
  wire [15:0] a_mask;
  wire [127:0] a_data;
`ifdef FC_AXI4_LOWERED
  // CIRCT has already specialized the parameters.
  NativeAXI4TL dut (
`else
  NativeAXI4TL #(.ID_BITS(ID_BITS), .DEPTH(DEPTH)) dut (
`endif
    .auto_buffer_out_a_valid(a_valid), .auto_buffer_out_a_ready(a_ready),
    .auto_buffer_out_a_bits_opcode(a_opcode), .auto_buffer_out_a_bits_param(a_param),
    .auto_buffer_out_a_bits_size(a_size), .auto_buffer_out_a_bits_source(a_source),
    .auto_buffer_out_a_bits_address(a_address), .auto_buffer_out_a_bits_mask(a_mask),
    .auto_buffer_out_a_bits_data(a_data), .auto_buffer_out_a_bits_corrupt(a_corrupt),
    .auto_buffer_out_d_valid(d_valid), .auto_buffer_out_d_ready(d_ready),
    .auto_buffer_out_d_bits_opcode(d_opcode), .auto_buffer_out_d_bits_param(d_param),
    .auto_buffer_out_d_bits_size(d_size), .auto_buffer_out_d_bits_source(d_source),
    .auto_buffer_out_d_bits_sink(4'd0), .auto_buffer_out_d_bits_denied(d_denied),
    .auto_buffer_out_d_bits_data(d_data), .auto_buffer_out_d_bits_corrupt(d_corrupt), .*
  );

  wire [191:0] a_payload = {a_valid,a_opcode,a_param,a_size,a_source,a_address,a_mask,a_data,a_corrupt};
  wire [ID_BITS+67:0] r_payload = {io_axi_rvalid,io_axi_rid,io_axi_rdata,io_axi_rresp,io_axi_rlast};
  wire [ID_BITS+2:0] b_payload = {io_axi_bvalid,io_axi_bid,io_axi_bresp};
  reg [191:0] held_a;
  reg [ID_BITS+67:0] held_r;
  reg [ID_BITS+2:0] held_b;
  bit stall_a, stall_r, stall_b;
  bit [15:0] pending;
  integer requests=0;
  always @(posedge clock) begin
    if (reset) begin
      if ({io_axi_arready,io_axi_awready,io_axi_wready,io_axi_rvalid,io_axi_bvalid,a_valid,d_ready} !== 0)
        $fatal(1, "handshake during reset");
      pending = 0;
      stall_a = 0; stall_r = 0; stall_b = 0;
    end else begin
      if (stall_a && held_a !== a_payload) $fatal(1, "A changed under stall");
      if (stall_r && held_r !== r_payload) $fatal(1, "R changed under stall");
      if (stall_b && held_b !== b_payload) $fatal(1, "B changed under stall");
      stall_a = a_valid && !a_ready; held_a = a_payload;
      stall_r = io_axi_rvalid && !io_axi_rready; held_r = r_payload;
      stall_b = io_axi_bvalid && !io_axi_bready; held_b = b_payload;
      if (a_valid && a_ready) begin
        if (a_source >= DEPTH || pending[a_source]) $fatal(1, "bad TL source %d", a_source);
        pending[a_source] = 1;
        requests = requests + 1;
      end
      if (d_valid && d_ready) begin
        if (!pending[d_source]) $fatal(1, "unmatched D accepted");
        pending[d_source] = 0;
      end
    end
  end

  // Call drivers on a falling edge. Sample the handshake on the rising edge.
  task automatic ar(input [ID_BITS-1:0] id, input [63:0] addr, input [7:0] len,
                    input [2:0] size, input [1:0] burst, input lock=0);
    {io_axi_arid,io_axi_araddr,io_axi_arlen,io_axi_arsize,io_axi_arburst,io_axi_arlock} =
      {id,addr,len,size,burst,lock};
    io_axi_arvalid = 1;
    do @(posedge clock); while (!io_axi_arready);
    @(negedge clock); io_axi_arvalid = 0;
  endtask

  task automatic aw(input [ID_BITS-1:0] id, input [63:0] addr, input [7:0] len,
                    input [2:0] size, input [1:0] burst, input lock=0);
    {io_axi_awid,io_axi_awaddr,io_axi_awlen,io_axi_awsize,io_axi_awburst,io_axi_awlock} =
      {id,addr,len,size,burst,lock};
    io_axi_awvalid = 1;
    do @(posedge clock); while (!io_axi_awready);
    @(negedge clock); io_axi_awvalid = 0;
  endtask

  task automatic w(input [63:0] data, input [7:0] strb, input last);
    {io_axi_wdata,io_axi_wstrb,io_axi_wlast} = {data,strb,last};
    io_axi_wvalid = 1;
    do @(posedge clock); while (!io_axi_wready);
    @(negedge clock); io_axi_wvalid = 0;
  endtask

  task automatic r(input [ID_BITS-1:0] id, input [63:0] data, input [1:0] resp, input last);
    io_axi_rready = 1;
    do @(posedge clock); while (!io_axi_rvalid);
    if (r_payload !== {1'b1,id,data,resp,last})
      $fatal(1, "bad R id=%h data=%h status=%h last=%b", io_axi_rid,io_axi_rdata,io_axi_rresp,io_axi_rlast);
    @(negedge clock); io_axi_rready = 0;
  endtask

  task automatic b(input [ID_BITS-1:0] id, input [1:0] resp);
    io_axi_bready = 1;
    do @(posedge clock); while (!io_axi_bvalid);
    if (b_payload !== {1'b1,id,resp})
      $fatal(1, "bad B id=%h status=%h", io_axi_bid,io_axi_bresp);
    @(negedge clock); io_axi_bready = 0;
  endtask

  task automatic check_a(input [2:0] op, input [31:0] addr, input [3:0] size,
                         input [15:0] mask, input [63:0] data);
    while (!a_valid) @(negedge clock);
    if ({a_opcode,a_address,a_size,a_mask,a_param,a_corrupt} !== {op,addr,size,mask,3'b0,1'b0})
      $fatal(1, "bad A op=%d addr=%h size=%d mask=%h", a_opcode,a_address,a_size,a_mask);
    if (op==PUT && (addr[3] ? a_data[127:64] : a_data[63:0]) !== data)
      $fatal(1, "bad A data %h", a_data);
  endtask

  task automatic a(input [2:0] op, input [31:0] addr, input [3:0] size,
                   input [15:0] mask, input [63:0] data, output [3:0] tag);
    check_a(op,addr,size,mask,data);
    tag = a_source; a_ready = 1;
    @(negedge clock); a_ready = 0;
  endtask

  task automatic d(input [3:0] tag, input [2:0] op, input [3:0] size,
                   input [127:0] data, input denied=0, input corrupt=0);
    {d_source,d_opcode,d_size,d_data,d_denied,d_corrupt} = {tag,op,size,data,denied,corrupt};
    d_valid = 1;
    @(posedge clock);
    if (!d_ready) $fatal(1, "D backpressure on source %d", tag);
    @(negedge clock); d_valid = 0;
  endtask

  // Drive all five channels concurrently through many wraps of the queues.
  // The manager throttles A and D independently and returns the highest
  // outstanding tag first. Check address, beat and error attribution.
  localparam integer BURSTS=40, BEATS=BURSTS*4;
  task automatic concurrent_transfers;
    integer cycle, reads, writes, j;
    reg [15:0] read_tag, error_tag;
    reg [63:0] payload [0:15];
    begin
      cycle=0; reads=0; writes=0;
      fork
        begin : address_reads
          integer n;
          for (n=0;n<BURSTS;n=n+1) ar(n,BASE+n*32,3,3,INCR);
        end
        begin : address_writes
          integer n;
          for (n=0;n<BURSTS;n=n+1) aw(~n,BASE+16384+n*32,3,3,INCR);
        end
        begin : data_writes
          integer n;
          for (n=0;n<BEATS;n=n+1) w(n,8'hff,n%4==3);
        end
        begin : read_results
          integer n;
          for (n=0;n<BEATS;n=n+1) begin
            if (n%5==0) repeat (7) @(negedge clock);
            r(n/4,n%13==1 ? 0 : n,n%13==1 ? SLVERR : OKAY,n%4==3);
          end
        end
        begin : write_results
          integer n;
          for (n=0;n<BURSTS;n=n+1) begin
            if (n%3==0) repeat (13) @(negedge clock);
            b(~n,n%5==0 ? SLVERR : OKAY);
          end
        end
        begin : manager
          while (reads+writes<2*BEATS || pending!=0) begin
            cycle = cycle+1;
            a_ready = cycle%5!=0;
            d_valid = pending!=0 && cycle%7>=2;
            if (d_valid) begin
              for (j=0;j<DEPTH;j=j+1) if (pending[j]) d_source=j;
              d_opcode=read_tag[d_source]; d_size=3;
              d_data={2{payload[d_source]}};
              d_denied=error_tag[d_source]; d_corrupt=0;
            end
            @(posedge clock);
            if (d_valid && !d_ready) $fatal(1,"D blocked under load");
            if (a_valid && a_ready) begin
              read_tag[a_source]=(a_opcode==GET);
              if (a_opcode==GET) begin
                check_a(GET,BASE+8*reads,3,reads%2 ? 16'hff00 : 16'hff,0);
                payload[a_source]=reads;
                error_tag[a_source]=(reads%13==1);
                reads=reads+1;
              end else begin
                check_a(PUT,BASE+16384+8*writes,3,writes%2 ? 16'hff00 : 16'hff,writes);
                error_tag[a_source]=(writes%20==2);
                writes=writes+1;
              end
            end
            @(negedge clock);
          end
          if (reads!=BEATS || writes!=BEATS) $fatal(1,"beat count mismatch");
          a_ready=0; d_valid=0;
        end
      join
    end
  endtask

  reg [3:0] tags [0:DEPTH-1];
  reg [3:0] tag;
  integer i;
  initial begin
    repeat (2) @(negedge clock);
    reset = 0;
    // No responses until every read is in flight. Then preload *both*
    // write channels, W before AW, while the whole source pool is full.
    for (i=0;i<DEPTH;i=i+1) ar(MAX_ID-(i%3), BASE+i*8, 0, 3, INCR);
    if (io_axi_arready) $fatal(1, "AR overflow");
    for (i=0;i<DEPTH;i=i+1) begin
      a(GET, BASE+i*8, 3, i%2 ? 16'hff00 : 16'h00ff, 0, tag);
      tags[i]=tag;
    end
    for (i=0;i<DEPTH;i=i+1) w(64'h12345678_9abc0000+i, 8'ha5, 1);
    if (io_axi_wready) $fatal(1, "W overflow");
    for (i=0;i<DEPTH;i=i+1) aw(i%3, BASE+256+i*8, 0, 3, INCR);
    if (io_axi_awready || a_valid) $fatal(1, "AW or TL overflow");
    for (i=DEPTH-1;i>=0;i=i-1) begin
      d(tags[i],1,3,{64'h2000+i,64'h1000+i});
      if (i && io_axi_rvalid) $fatal(1, "R bypassed an earlier ID");
    end
    // Stall R. All write beats still issue, including repeated AWIDs.
    for (i=0;i<DEPTH;i=i+1) begin
      a(PUT,BASE+256+i*8,3,i%2 ? 16'ha500 : 16'h00a5,64'h12345678_9abc0000+i,tag);
      tags[i]=tag;
    end
    for (i=DEPTH-1;i>=0;i=i-1) begin
      d(tags[i],0,3,0,i==1);
      if (i && io_axi_bvalid) $fatal(1, "B bypassed an earlier ID");
    end
    if (!io_axi_rvalid || !io_axi_bvalid) $fatal(1, "R and B cannot coexist");
    for (i=0;i<DEPTH;i=i+1)
      r(MAX_ID-(i%3), (i%2 ? 64'h2000 : 64'h1000)+i, OKAY, 1);

    // Stall B, issue unaligned RAM reads. Higher lanes and RLAST must
    // follow the original beat address, even when D returns in reverse.
    ar(1,BASE+13,1,2,INCR);
    a(GET,BASE+12,2,16'hf000,0,tag);
    a(GET,BASE+16,2,16'h000f,0,tags[1]);
    d(tags[1],1,2,99);
    d(tag,1,2,{64'hdeadcafe_00000000,64'b0});
    r(1,64'hdeadcafe_00000000,OKAY,0); r(1,99,OKAY,1);
    for (i=0;i<DEPTH;i=i+1) b(i%3,i==1 ? SLVERR : OKAY);

    // A write waiting for W must not stop reads. Complete older D while
    // A is stalled, then corrupt the next D to exercise read error mapping.
    aw(MAX_ID,BASE+5,1,2,INCR);
    ar(0,BASE+10,1,1,FIXED);
    a(GET,BASE+10,1,16'h0c00,0,tag);
    check_a(GET,BASE+10,1,16'h0c00,0);
    d(tag,1,1,{64'hcafe0000,64'b0});
    a(GET,BASE+10,1,16'h0c00,0,tag);
    d(tag,1,1,0,0,1);
    w(11,8'he0,0); w(22,8'h09,1);
    a(PUT,BASE+4,2,16'he0,11,tag);
    a(PUT,BASE+8,2,16'h0900,22,tags[1]);
    d(tags[1],0,2,0);
    d(tag,0,2,0,1);
    b(MAX_ID,SLVERR);
    r(0,64'hcafe0000,OKAY,0); r(0,0,SLVERR,1);

    // WRAP, byte lanes, and all 256 beats of a maximal INCR. A and D
    // handshake together. Deliberately use D.ready before A.ready.
    ar(0,BASE+15,3,0,WRAP);
    for (i=0;i<4;i=i+1) begin
      check_a(GET,BASE+12+((i+3)%4),0,16'h1000 << ((i+3)%4),0);
      if (!d_ready) $fatal(1,"manager requires D.ready");
      a_ready=1; d(a_source,1,0,{64'hff00+i,64'b0}); a_ready=0;
      r(0,64'hff00+i,OKAY,i==3);
    end
    aw(1,BASE,255,3,INCR);
    for (i=0;i<256;i=i+1) begin
      w(i,8'hff,i==255);
      check_a(PUT,BASE+8*i,3,i%2 ? 16'hff00 : 16'h00ff,i);
      if (io_axi_bvalid) $fatal(1, "early B");
      a_ready=1; d(a_source,0,3,0); a_ready=0;
    end
    b(1,OKAY);

    // Errors without fabric traffic. Never truncate a high address.
    ar(1,64'h1_80000000,0,3,INCR); r(1,0,DECERR,1);
    ar(0,BASE+4092,1,2,INCR); r(0,0,DECERR,0); r(0,0,DECERR,1);
    ar(1,BASE+2,0,1,WRAP); r(1,0,DECERR,1);
    ar(0,BASE,0,4,INCR); r(0,0,DECERR,1);
    ar(0,32'h1001,0,1,FIXED); r(0,0,DECERR,1);
    aw(1,BASE,1,3,INCR,1); w(1,255,0); w(2,255,1); b(1,DECERR);
    aw(0,BASE,0,3,INCR); w(9,0,1); b(0,OKAY);
    aw(0,BASE,0,1,INCR); w(9,4,1); b(0,SLVERR);
    aw(1,BASE,1,3,INCR); w(9,255,1); b(1,SLVERR);
    aw(0,BASE,0,3,INCR); w(9,255,0); b(0,SLVERR);
    if (a_valid || pending) $fatal(1, "local errors leaked to A");

    // Wrong tag must not complete a live read. A valid source with a
    // wrong opcode or size is reported on R, not silently accepted.
    ar(0,BASE,1,3,INCR);
    a(GET,BASE,3,255,0,tag);
    d_valid=1; d_source=tag ^ 15;
    @(posedge clock); if (d_ready) $fatal(1, "wrong source");
    @(negedge clock); d_valid=0;
    d(tag,0,3,1);
    a(GET,BASE+8,3,16'hff00,0,tag);
    d(tag,1,2,2);
    r(0,0,SLVERR,0); r(0,0,SLVERR,1);

    concurrent_transfers();

    // Reset while responses are pending and a new A is stalled.
    ar(1,BASE,1,3,INCR);
    a(GET,BASE,3,255,0,tag);
    reset=1;
    @(negedge clock); reset=0;
    @(negedge clock);
    if (io_axi_bvalid || io_axi_rvalid || a_valid || d_ready) $fatal(1, "reset leaked traffic");
    aw(0,BASE,0,3,INCR); w(8,0,1); b(0,OKAY);
`ifdef FC_AXI4_LOWERED
    $display("PASS AXI4/TL through CIRCT depth=%0d id_bits=%0d requests=%0d", DEPTH,ID_BITS,requests);
`else
    $display("PASS AXI4/TL depth=%0d id_bits=%0d requests=%0d", DEPTH,ID_BITS,requests);
`endif
    $finish;
  end
endmodule
