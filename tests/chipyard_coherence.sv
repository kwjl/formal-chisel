// Synthetic TL-C clients exercise delayed and first-beat GrantAck, probe
// races, voluntary C traffic and stalled multi-beat reads/writes.
module test #(parameter integer N = 3);
  localparam integer LAST = N - 1;
  localparam [31:0] X = 32'h80000000, Y = 32'h80000040, Z = 32'h80001000;
  localparam [N-1:0] FIRST = N'(1), SECOND = N'(2), HIGH = N'(1) << LAST;
  reg clock = 0, reset = 1;
  always #5 clock = ~clock;
  reg [N-1:0] av, br, cv, dr, ev, ac;
  reg [N-1:0][2:0] ao, co;
  reg [N-1:0][3:0] az, asrc, csrc;
  reg [N-1:0][31:0] aa, ca;
  reg [N-1:0][127:0] ad, cd;
  reg [N-1:0][15:0] am;
  wire [N-1:0] ar, bv, cr, dv, er, denied, corrupt;
  wire [N-1:0][2:0] bo, dop;
  wire [N-1:0][1:0] bp, dp;
  wire [N-1:0][3:0] bz, bsrc, dz, dsrc, dsink;
  wire [N-1:0][31:0] ba;
  wire [N-1:0][127:0] dd;
  wire valid, fault;
  wire [31:0] address;
  wire [127:0] wdata;
  wire [15:0] wmask;
  reg [127:0] mem [0:511];
  reg [1:0] tick = 0;
  wire ready = tick == 2;
  wire error = address == 32'hdead0 || address == 32'h800000a0;
  NativeCoherence #(.N(N)) dut (
    .clock(clock), .reset(reset), .valid(valid), .ready(ready),
    .address(address), .wdata(wdata), .wmask(wmask),
    .rdata(mem[address[12:4]]), .error(error), .fault(fault),
    .auto_buffer_out_a_ready(ar), .auto_buffer_out_a_valid(av),
    .auto_buffer_out_a_bits_opcode(ao), .auto_buffer_out_a_bits_size(az),
    .auto_buffer_out_a_bits_param({N{3'd0}}), .auto_buffer_out_a_bits_source(asrc),
    .auto_buffer_out_a_bits_address(aa), .auto_buffer_out_a_bits_mask(am),
    .auto_buffer_out_a_bits_data(ad), .auto_buffer_out_a_bits_corrupt(ac),
    .auto_buffer_out_b_ready(br), .auto_buffer_out_b_valid(bv),
    .auto_buffer_out_b_bits_opcode(bo), .auto_buffer_out_b_bits_param(bp),
    .auto_buffer_out_b_bits_size(bz), .auto_buffer_out_b_bits_source(bsrc),
    .auto_buffer_out_b_bits_address(ba),
    .auto_buffer_out_c_ready(cr), .auto_buffer_out_c_valid(cv),
    .auto_buffer_out_c_bits_opcode(co), .auto_buffer_out_c_bits_param({N{3'd1}}),
    .auto_buffer_out_c_bits_size({N{4'd6}}), .auto_buffer_out_c_bits_source(csrc),
    .auto_buffer_out_c_bits_address(ca), .auto_buffer_out_c_bits_data(cd),
    .auto_buffer_out_c_bits_corrupt({N{1'd0}}),
    .auto_buffer_out_d_ready(dr), .auto_buffer_out_d_valid(dv),
    .auto_buffer_out_d_bits_opcode(dop), .auto_buffer_out_d_bits_param(dp),
    .auto_buffer_out_d_bits_size(dz), .auto_buffer_out_d_bits_source(dsrc),
    .auto_buffer_out_d_bits_sink(dsink), .auto_buffer_out_d_bits_denied(denied),
    .auto_buffer_out_d_bits_corrupt(corrupt), .auto_buffer_out_d_bits_data(dd),
    .auto_buffer_out_e_ready(er), .auto_buffer_out_e_valid(ev),
    .auto_buffer_out_e_bits_sink({N{4'd0}})
  );

  integer i, reads = 0, writes = 0;
  reg stalled = 0;
  reg [175:0] saved;
  always @(posedge clock) begin
    tick <= tick == 2 ? 0 : tick + 1;
    if (stalled && (!valid || {address, wdata, wmask} !== saved))
      $fatal(1, "memory request changed while stalled");
    stalled <= valid && !ready;
    saved <= {address, wdata, wmask};
    if (valid && ready) begin
      if (|wmask) writes <= writes + 1;
      else reads <= reads + 1;
      for (i=0; i<16; i=i+1)
        if (wmask[i]) mem[address[12:4]][8*i+:8] <= wdata[8*i+:8];
    end
  end

  task automatic request(input integer h, input [2:0] op, input [3:0] src, sz,
                         input [31:0] addr, input [15:0] mask, input [127:0] payload);
    begin
      ao[h] = op; az[h] = sz; asrc[h] = src; aa[h] = addr;
      am[h] = mask; ad[h] = payload; av[h] = 1;
      @(posedge clock);
      while (ar[h] !== 1) @(posedge clock);
      @(negedge clock);
      av[h] = 0;
    end
  endtask

  task automatic probe(input [N-1:0] targets, input [31:0] addr);
    integer j;
    begin
      repeat (2) begin
        @(posedge clock);
        if (bv !== targets || valid) $fatal(1, "wrong/missing probe %h vs %h", bv, targets);
        for (j=0; j<N; j=j+1)
          if (targets[j] && {bo[j],bp[j],bsrc[j],ba[j],bz[j]} !== {3'd6,2'd2,4'd0,addr,4'd6})
            $fatal(1, "bad probe fields at hart %0d", j);
      end
      @(negedge clock);
      br = targets;
      @(negedge clock);
      br = 0;
    end
  endtask

  task automatic send_c(input integer h, input [2:0] op, input [31:0] addr,
                        input [127:0] data0);
    integer j;
    begin
      cv[h] = 1; co[h] = op; csrc[h] = op[1] ? 4'd3 : 4'd0; ca[h] = addr;
      for (j=0; j < (op[0] ? 4 : 1); j=j+1) begin
        cd[h] = data0 + j;
        @(posedge clock);
        while (cr[h] !== 1) @(posedge clock);
        @(negedge clock);
      end
      cv[h] = 0;
    end
  endtask

  // Hold each D beat for two cycles, then accept it. Rocket can only
  // accept the first grant beat if the manager accepts E that same cycle.
  task automatic response(input integer h, input [2:0] op, input [3:0] src, sz,
                          input [127:0] data0, input early, bad);
    integer j;
    begin
      for (j=0; j < (op[0] && sz > 4 ? 1 << (sz-4) : 1); j=j+1) begin
        while (dv[h] !== 1) @(negedge clock);
        repeat (2) begin
          @(posedge clock);
          if (dv !== (N'(1)<<h) ||
              {dop[h],dp[h],dz[h],dsrc[h],dsink[h],denied[h],corrupt[h]} !==
              {op,2'd0,sz,src,4'd0,bad,bad && op[0]})
            $fatal(1, "bad D response hart=%0d opcode=%0d src=%0d", h, dop[h], dsrc[h]);
          if (op[0] && !bad && dd[h] !== data0 + j)
            $fatal(1, "bad multibeat response %h vs %h", dd[h], data0 + j);
        end
        @(negedge clock);
        if (early && j == 0) begin
          if (er !== (N'(1)<<h)) $fatal(1, "early E not accepted");
          ev[h] = 1;
        end
        dr[h] = 1;
        @(negedge clock);
        dr[h] = 0; ev[h] = 0;
      end
    end
  endtask

  task automatic finish_grant(input integer h);
    begin
      if (er !== (N'(1)<<h)) $fatal(1, "wrong E destination");
      ev[h] = 1;
      @(negedge clock);
      ev[h] = 0;
    end
  endtask

  integer j;
  initial begin
    repeat (2000) @(posedge clock);
    $fatal(1, "TL-C timeout, state=%d pending=%h, allocated=%h", dut.state, dut.pending, dut.allocated);
  end
  initial begin
    av = 0; cv = 0; ev = 0; br = 0; dr = 0; ac = 0;
    for (j=0; j<512; j=j+1) mem[j] = j;
    repeat (3) @(negedge clock);
    reset = 0;
    request(0,6,0,6,Y,'1,0);
    response(0,5,0,6,4,1,0);
    request(0,6,1,6,X,'1,0);
    response(0,5,1,6,0,0,0);
    // Dirty eviction while BOOM is still waiting to complete its refill.
    send_c(0,7,Y,128'hface00);
    response(0,6,3,6,0,0,0);
    if (mem[7] !== 128'hface03) $fatal(1, "lost eviction");
    finish_grant(0);
    if (N > 1) begin
      request(1,6,4,6,X,'1,0);
      // Hold a competing AcquireBlock for X while hart 0 responds to
      // the first probe. The competing request must survive the stall.
      av[0] = 1;
      probe(FIRST,X);
      send_c(0,5,X,128'hcafe00);
      response(1,5,4,6,128'hcafe00,0,0);
      finish_grant(1);
      @(posedge clock);
      if (ar !== FIRST) $fatal(1, "blocked Acquire did not resume");
      @(negedge clock);
      av[0] = 0;
      probe(SECOND,X);
      send_c(1,4,X,0);
      response(0,5,1,6,128'hcafe00,1,0);
      // Same tile, different client. I-cache must observe D-cache data.
      request(0,4,8,6,X,'1,0);
      probe(FIRST,X);
      send_c(0,5,X,128'hbabe00);
      response(0,1,8,6,128'hbabe00,0,0);
      // Z conflicts with X. The directory must fall back to all prior owners.
      request(LAST,7,1,6,Z,'1,0);
      probe((FIRST|SECOND)&~HIGH,Z);
      if (LAST != 1) send_c(1,4,Z,0);
      send_c(0,4,Z,0);
      response(LAST,4,1,6,0,1,0);
      request(0,4,8,6,X,'1,0);
      probe(FIRST|SECOND|HIGH,X);
      // An unrelated voluntary release is legal between probe responses.
      if (LAST != 1) send_c(1,4,X,0);
      send_c(LAST,6,Z,0);
      response(LAST,6,3,6,0,0,0);
      send_c(LAST,4,X,0);
      send_c(0,4,X,0);
      response(0,1,8,6,128'hbabe00,0,0);
    end else begin
      request(0,4,8,6,X,'1,0);
      probe(FIRST,X);
      send_c(0,5,X,128'hbabe00);
      response(0,1,8,6,128'hbabe00,0,0);
    end
    request(0,1,5,5,32'h4140,16'hffff,128'hff00);
    request(0,1,5,5,32'h4140,16'h0003,128'hdeadff01);
    response(0,0,5,5,0,0,0);
    request(0,4,7,5,32'h4140,'1,0);
    response(0,1,7,5,128'hff00,0,0);
    request(0,4,6,2,32'hdead0,'1,0);
    response(0,1,6,2,0,0,1);
    if (fault !== 0) $fatal(1, "ordinary D denial raised a fatal fault");
    // A failed writeback cannot be expressed by a denied ReleaseAck.
    send_c(0,7,32'h80000080,128'he00);
    response(0,6,3,6,0,0,0);
    repeat (4) @(negedge clock);
    if (fault !== 1) $fatal(1, "missing sticky writeback failure");
    reset = 1;
    @(negedge clock);
    if (fault !== 0) $fatal(1, "fault not cleared on reset");
    $display("PASS TL-C N=%0d, reads=%0d, writes=%0d", N, reads, writes);
    $finish;
  end
endmodule
