// Split-phase sector memory with explicit response order. Two TL-C
// clients and two AXI write-through clients share the real manager.
module test #(parameter integer DEPTH=4, N=4);
  localparam [31:0] X=32'h80000000, Y=X+64, Z=X+128, ROM=32'h10000;
  localparam [N-1:0] WT=4'b1100;
  bit clock, reset=1;
  always #5 clock = !clock;
  integer phase;
  bit [N-1:0] av, br, cv, dr, ev;
  bit [N-1:0][2:0] ao, ap, co, cp;
  bit [N-1:0][3:0] az, asrc, csrc, esink;
  bit [N-1:0][31:0] aa, ca;
  bit [N-1:0][127:0] ad, cd;
  bit [N-1:0][15:0] am;
  bit [N-1:0][5:0] atomic_op;
  wire [N-1:0] ar, bv, cr, dv, er, denied, corrupt, exokay, iv;
  wire [N-1:0][2:0] bo, dop;
  wire [N-1:0][1:0] bp, dp;
  wire [N-1:0][3:0] bz, bsrc, dz, dsrc, dsink;
  wire [N-1:0][31:0] ba, ia;
  wire [N-1:0][127:0] dd;
  bit [N-1:0] ir;
  wire valid, fault;
  wire [3:0] tag;
  wire [31:0] address;
  wire [127:0] wdata;
  wire [15:0] wmask;
  bit ready, resp_valid, resp_error;
  bit [3:0] resp_tag;
  bit [127:0] resp_data;
  NativeFabric
`ifndef FC_FABRIC_LOWERED
    #(.N(N), .DEPTH(DEPTH), .WT(WT), .PROBE_SOURCES(16'h0053))
`endif
  dut (
    .clock(clock), .reset(reset), .fabric_fault(fault),
    .valid(valid), .ready(ready), .tag(tag), .address(address), .wmask(wmask), .wdata(wdata),
    .resp_valid(resp_valid), .resp_error(resp_error), .resp_tag(resp_tag), .resp_data(resp_data),
    .cpu_atomic(atomic_op), .cpu_exokay(exokay),
    .inv_valid(iv), .inv_address(ia), .inv_ready(ir),
    .auto_buffer_out_a_ready(ar), .auto_buffer_out_a_valid(av),
    .auto_buffer_out_a_bits_opcode(ao), .auto_buffer_out_a_bits_size(az),
    .auto_buffer_out_a_bits_param(ap), .auto_buffer_out_a_bits_source(asrc),
    .auto_buffer_out_a_bits_address(aa), .auto_buffer_out_a_bits_mask(am),
    .auto_buffer_out_a_bits_data(ad), .auto_buffer_out_a_bits_corrupt({N{1'b0}}),
    .auto_buffer_out_b_ready(br), .auto_buffer_out_b_valid(bv),
    .auto_buffer_out_b_bits_opcode(bo), .auto_buffer_out_b_bits_param(bp),
    .auto_buffer_out_b_bits_size(bz), .auto_buffer_out_b_bits_source(bsrc),
    .auto_buffer_out_b_bits_address(ba),
    .auto_buffer_out_c_ready(cr), .auto_buffer_out_c_valid(cv),
    .auto_buffer_out_c_bits_opcode(co), .auto_buffer_out_c_bits_param(cp),
    .auto_buffer_out_c_bits_size({N{4'd6}}), .auto_buffer_out_c_bits_source(csrc),
    .auto_buffer_out_c_bits_address(ca), .auto_buffer_out_c_bits_data(cd),
    .auto_buffer_out_c_bits_corrupt({N{1'b0}}),
    .auto_buffer_out_d_ready(dr), .auto_buffer_out_d_valid(dv),
    .auto_buffer_out_d_bits_opcode(dop), .auto_buffer_out_d_bits_param(dp),
    .auto_buffer_out_d_bits_size(dz), .auto_buffer_out_d_bits_source(dsrc),
    .auto_buffer_out_d_bits_sink(dsink), .auto_buffer_out_d_bits_denied(denied),
    .auto_buffer_out_d_bits_corrupt(corrupt), .auto_buffer_out_d_bits_data(dd),
    .auto_buffer_out_e_ready(er), .auto_buffer_out_e_valid(ev),
    .auto_buffer_out_e_bits_sink(esink)
  );

  // Record accepted requests by tag. Check that every stalled output
  // remains stable while other clients and the RAM complete transfers.
  bit [15:0] pending;
  bit [31:0] addr [0:15];
  bit [127:0] payload [0:15];
  bit [15:0] mask [0:15];
  bit [N-1:0] blocked;
  bit stall;
  logic [179:0] saved;
  integer issued;
  initial #50000 $fatal(1, "fabric timeout phase=%0d A=%b B=%b C=%b D=%b pend=%h",phase,av,bv,cv,dv,pending);
  always @(posedge clock) begin
    if (reset) begin
      pending <= 0;
      stall <= 0;
      issued <= 0;
    end else begin
      if (fault) $fatal(1,"unexpected protocol fault in phase %0d",phase);
      if (|(ar & blocked)) $fatal(1,"same-line/source hazard or A used C credit");
      if (|(iv & ~WT) || |(bv & WT)) $fatal(1,"wrong snoop type");
      if (stall && (!valid || {tag,address,wdata,wmask} !== saved)) $fatal(1,"stalled RAM changed");
      stall <= valid && !ready;
      saved <= {tag,address,wdata,wmask};
      if (valid && ready) begin
        if (pending[tag] || tag >= DEPTH) $fatal(1,"bad RAM tag %h",tag);
        pending[tag] <= 1;
        addr[tag] <= address;
        payload[tag] <= wdata;
        mask[tag] <= wmask;
        issued <= issued + 1;
      end
      if (resp_valid) begin
        if (!pending[resp_tag]) $fatal(1,"no memory request for response");
        pending[resp_tag] <= 0;
      end
    end
  end
  for (genvar h=0;h<N;h=h+1) begin : monitor
    bit sb,sd,si;
    logic [44:0] saved_b;
    logic [147:0] saved_d;
    logic [31:0] saved_i;
    wire [44:0] b = {bo[h],bp[h],bz[h],bsrc[h],ba[h]};
    wire [147:0] d = {dop[h],dp[h],dz[h],dsrc[h],dsink[h],denied[h],corrupt[h],exokay[h],dd[h]};
    always @(posedge clock) begin
      if (reset) {sb,sd,si} <= 0;
      else begin
        if (sb && (!bv[h] || b !== saved_b)) $fatal(1,"B changed under stall");
        if (sd && (!dv[h] || d !== saved_d)) $fatal(1,"D changed under stall");
        if (si && (!iv[h] || ia[h] !== saved_i)) $fatal(1,"invalidation changed under stall");
        sb <= bv[h] && !br[h];
        sd <= dv[h] && !dr[h];
        si <= iv[h] && !ir[h];
        saved_b <= b;
        saved_d <= d;
        saved_i <= ia[h];
      end
    end
  end

  function automatic integer find(input [31:0] a);
    integer k;
    begin
      find = -1;
      for (k=0;k<DEPTH;k=k+1)
        if (pending[k] && addr[k]==a) find = k;
    end
  endfunction
  task automatic memory(input [31:0] a, input [127:0] data,
                        input [15:0] m=0, input err=0);
    integer k;
    reg [127:0] bytes;
    begin
      while (find(a)<0) @(negedge clock);
      k = find(a);
      for (integer i=0;i<16;i=i+1) bytes[i*8+:8]={8{m[i]}};
      if (mask[k] !== m || ((payload[k]^data) & bytes) !== 0)
        $fatal(1,"RAM address=%h data=%h mask=%h expected=%h/%h",a,payload[k],mask[k],data,m);
      resp_tag=k;
      resp_data=data;
      resp_valid=1;
      resp_error=err;
      @(negedge clock);
      resp_valid=0;
      resp_error=0;
    end
  endtask
  task automatic start(input integer p);
    phase=p;
    reset=1;
    {av,br,cv,dr,ev,blocked}=0;
    atomic_op=0;
    ready=1;
    ir='1;
    repeat(2) @(negedge clock);
    reset=0;
  endtask
  task automatic setup(input integer h, input [3:0] src, input [31:0] a,
                       input [2:0] op=4, input [3:0] size=4,
                       input [127:0] data=0, input [15:0] m=16'hffff, input [5:0] at=0);
    ao[h]=op;
    ap[h]=op==6 ? 1 : 0;
    az[h]=size;
    asrc[h]=src;
    aa[h]=a;
    ad[h]=data;
    am[h]=m;
    av[h]=1;
    atomic_op[h]=at;
  endtask
  task automatic accepted(input integer h);
    do @(posedge clock); while (!ar[h]);
    @(negedge clock);
    av[h]=0;
    atomic_op[h]=0;
  endtask
  task automatic a(input integer h, input [3:0] src, input [31:0] addr_a,
                   input [2:0] op=4, input [3:0] size=4,
                   input [127:0] data=0, input [15:0] m=16'hffff, input [5:0] at=0);
    setup(h,src,addr_a,op,size,data,m,at);
    accepted(h);
  endtask
  task automatic d(input integer h, input [3:0] src, input [127:0] data,
                   input [2:0] op=1, input [3:0] size=4, input success=0,
                   input err=0, input early_e=0);
    while (dv[h] !== 1) @(negedge clock);
    if ({dop[h],dsrc[h],dz[h],denied[h],corrupt[h],exokay[h]} !== {op,src,size,err,err && op[0],success} ||
        (op[0] && !err && dd[h] !== data))
      $fatal(1,"bad D h=%d src=%h/%h op=%d data=%h/%h exc=%b",h,dsrc[h],src,dop[h],dd[h],data,exokay[h]);
    dr[h]=1;
    if (early_e) begin
      esink[h]=dsink[h];
      ev[h]=1;
      if (!er[h]) $fatal(1,"blocked early GrantAck");
    end
    @(negedge clock);
    dr[h]=0;
    ev[h]=0;
  endtask
  task automatic acquire_line(input [31:0] block, input [3:0] src,
                              input early, output [3:0] sink, input integer h=0);
    a(h,src,block,6,6);
    for (integer i=0;i<4;i=i+1) memory(block+16*i,src*32+i);
    while (!dv[h]) @(negedge clock);
    sink=dsink[h];
    for (integer i=0;i<4;i=i+1) begin
      if (dsink[h] !== sink) $fatal(1,"changing sink");
      d(h,src,src*32+i,5,6,0,0,early && i==0);
    end
  endtask
  task automatic probe(input [31:0] block, input dirty, input integer h=0);
    reg [3:0] src;
    src=16'h0053 >> (4*h);
    while (!bv[h]) @(negedge clock);
    if ({bo[h],bp[h],bz[h],bsrc[h],ba[h]} !== {3'd6,2'd2,4'd6,src,block})
      $fatal(1,"wrong probe");
    br[h]=1;
    @(negedge clock);
    br[h]=0;
    cv[h]=1;
    ca[h]=block;
    csrc[h]=src;
    co[h]=dirty ? 5 : 4;
    cp[h]=dirty ? 1 : 5;
    for (integer i=0;i<(dirty ? 4 : 1);i=i+1) begin
      cd[h]=128'hb100+i;
      do @(posedge clock); while (!cr[h]);
      @(negedge clock);
    end
    cv[h]=0;
  endtask
  task automatic idle;
    repeat(4) @(negedge clock);
    if (valid || pending || av || bv || cv || dv || ev || iv || fault) $fatal(1,"undrained phase %d",phase);
  endtask

  task automatic concurrent_misses;
    // Three accepted reads and three distinct RAM IDs before any reply.
    // Hold the D for hart 1 while hart 0 retires its second read first.
    start(1);
    ready=0;
    a(0,1,X);
    a(0,2,Y);
    a(1,1,Z);
    repeat (3) @(negedge clock);
    if (!valid) $fatal(1,"no pending issue");
    ready=1;
    while ($countones(pending)!=3) @(negedge clock);
    setup(0,1,ROM);
    setup(2,4,X+16);
    blocked=4'b0101;
    memory(Z,333);
    memory(Y,222);
    while (!dv[0] || !dv[1]) @(negedge clock);
    memory(X,111);
    repeat (3) @(negedge clock);
    d(0,2,222);
    d(0,1,111);
    blocked=0;
    // The pending requests are both eligible once the old line retires.
    fork
      accepted(0);
      accepted(2);
    join
    memory(ROM,444);
    memory(X+16,555);
    d(0,1,444);
    d(2,4,555);
    d(1,1,333);
    idle();

    start(2);
    a(0,7,X,4,6);
    a(1,7,Y,4,6);
    for (integer i=0;i<4;i=i+1) begin
      while ($countones(pending)!=2) @(negedge clock);
      memory(Y+16*i,700+i);
      memory(X+16*i,600+i);
    end
    for (integer i=0;i<4;i=i+1) d(0,7,600+i,1,6);
    for (integer i=0;i<4;i=i+1) d(1,7,700+i,1,6);
    idle();
  endtask

  task automatic full_fabric;
    reg [3:0] x_sink,y_sink;
    begin
      start(3);
      acquire_line(X,0,0,x_sink);
      setup(1,1,X);
      blocked[1]=1;
      acquire_line(Y,2,1,y_sink);
      if (x_sink == y_sink) $fatal(1,"live grant sink reused");
      esink[0]=x_sink;
      ev[0]=1;
      @(negedge clock);
      ev[0]=0;
      blocked[1]=0;
      accepted(1);
      while (!bv[0]) @(negedge clock);

      // A stalled probe and delayed C reply leave the remaining A engines
      // available. Saturate all of them, then require dirty C to drain.
      for (integer i=0;i<DEPTH-2;i=i+1) a(2,i,ROM+64*i);
      while ($countones(pending)!=DEPTH-2) @(negedge clock);
      setup(3,1,ROM+4096);
      blocked[3]=1;
      repeat(3) @(negedge clock);
      probe(X,1);
      for (integer i=0;i<4;i=i+1) begin
        memory(X+16*i,128'hb100+i,16'hffff);
        if (i<3 && find(X)>=0) $fatal(1,"read issued before writeback drained");
      end
      memory(X,128'hb100);
      d(1,1,128'hb100);
      blocked[3]=0;
      accepted(3);
      memory(ROM+4096,42);
      d(3,1,42);
      for (integer i=DEPTH-3;i>=0;i=i-1) begin
        memory(ROM+64*i,32+i);
        d(2,i,32+i);
      end
      idle();
    end
  endtask

  task automatic lr(input integer h, input [31:0] loc, input err=0);
    a(h,1,loc,4,3,0,16'hff,1);
    memory(loc,128'h7654,0,err);
    d(h,1,128'h7654,1,3,!err,err);
  endtask
  task automatic sc(input integer h, input [31:0] loc, input success, input err=0);
    integer before_sc;
    reg [15:0] lanes;
    reg [127:0] value;
    begin
      before_sc=issued;
      lanes=loc[3] ? 16'hff00 : 16'h00ff;
      value={2{64'h3456}};
      a(h,2,loc,1,3,value,lanes,2);
      if (success) memory(loc,value,lanes,err);
      d(h,2,0,0,3,success && !err,err);
      if (issued != before_sc+success) $fatal(1,"SC changed wrong number of sectors");
    end
  endtask
  task automatic reservations;
    reg [3:0] sink;
    begin
      start(4);
      lr(2,X);
      lr(3,X);
      sc(2,X,1);
      sc(3,X,0);
      sc(2,X,0);
      lr(2,X);
      a(1,1,X+16,1,4,99);
      memory(X+16,99,16'hffff);
      d(1,1,0,0,4);
      sc(2,X,0);
      lr(3,X);
      a(2,1,Y,1,4,83);
      memory(Y,83,16'hffff);
      d(2,1,0,0,4);
      sc(3,X,1);
      lr(2,X);
      sc(2,X+8,0);
      sc(2,X,0);
      lr(2,X,1);
      sc(2,X,0);
      lr(2,X);
      sc(2,X,1,1);
      sc(2,X,0);
      // An AMO from another WT hart also invalidates reservations.
      lr(3,X);
      operation(6'h20,4,1,7,6,13);
      sc(3,X,0);
      // LR.W and SC.W to a high lane. A different size never matches.
      lr(2,X);
      a(2,2,X,1,2,32'hbeef,16'hf,2);
      d(2,2,0,0,2,0);
      a(2,1,X+12,4,2,0,16'hf000,1);
      memory(X+12,{32'hfeed,96'd0});
      d(2,1,{32'hfeed,96'd0},1,2,1);
      a(2,2,X+12,1,2,{32'hbeef,96'd0},16'hf000,2);
      memory(X+12,{32'hbeef,96'd0},16'hf000);
      d(2,2,0,0,2,1);
      lr(3,X);
      // An exclusive TL-C grant alone breaks the WT reservation, before
      // any of the modified data has been returned to the platform.
      acquire_line(X,3,1,sink);
      sc(3,X,0);

      // The next AMO must observe the *dirty* word after all four beats
      // write back. Its own write must finish before the original value
      // is delivered to the requesting hart.
      a(2,5,X,4,3,9,16'hff,6'h20);
      probe(X,1);
      for (integer i=0;i<4;i=i+1) memory(X+16*i,128'hb100+i,16'hffff);
      memory(X,128'hb100);
      memory(X,128'hb109,16'hff);
      d(2,5,128'hb100,1,3);
      idle();
    end
  endtask

  // A dirty eviction can race a probe that is still waiting for B.ready.
  // The later clean ProbeAck must not allow a read ahead of the writeback.
  task automatic release_race;
    reg [3:0] sink;
    begin
      start(7);
      acquire_line(X,1,1,sink);
      a(2,4,X,4,3,0,16'hff,1);
      while (!bv[0]) @(negedge clock);
      cv[0]=1;
      ca[0]=X;
      csrc[0]=6;
      co[0]=7;
      cp[0]=1;
      for (integer i=0;i<4;i=i+1) begin
        cd[0]=128'hc000+i;
        do @(posedge clock); while (!cr[0]);
        @(negedge clock);
      end
      cv[0]=0;
      probe(X,0);
      for (integer i=0;i<4;i=i+1) begin
        memory(X+16*i,128'hc000+i,16'hffff);
        if (i<3 && find(X)>=0) $fatal(1,"LR before dirty release drained");
      end
      d(0,6,0,6,6);
      memory(X,128'hc000);
      d(2,4,128'hc000,1,3,1);
      // A stale directory hint triggers another clean probe for the SC.
      fork
        sc(2,X,1);
        probe(X,0);
      join
      idle();
    end
  endtask

  // Present a late ReleaseData after the AMO has read its old value.
  // It must wait through the entire write and stalled D, then make progress.
  task automatic late_release;
    start(8);
    a(2,6,X,4,3,9,16'hff,6'h20);
    memory(X,22);
    ca[0]=X;
    co[0]=7;
    csrc[0]=6;
    cp[0]=1;
    cd[0]=128'hd000;
    cv[0]=1;
    fork
      begin
        do begin
          @(posedge clock);
          if (cr[0]) $fatal(1,"late writeback broke AMO exclusion");
        end while (!(dv[2] && dr[2]));
      end
      begin
        memory(X,31,16'hff);
        repeat (4) @(negedge clock);
        d(2,6,22,1,3);
      end
    join
    for (integer i=0;i<4;i=i+1) begin
      cd[0]=128'hd000+i;
      do @(posedge clock); while (!cr[0]);
      @(negedge clock);
    end
    cv[0]=0;
    for (integer i=0;i<4;i=i+1) memory(X+16*i,128'hd000+i,16'hffff);
    d(0,6,0,6,6);
    idle();
  endtask

  task automatic invalidations;
    start(5);
    ir[3]=0;
    a(2,6,X,4,3,9,16'hff,6'h20);
    while (!iv[3]) @(negedge clock);
    if (iv !== WT || ia[3] !== X || ia[2] !== X) $fatal(1,"wrong invalidation");
    setup(1,2,X+16);
    blocked[1]=1;
    a(3,1,Y);
    memory(Y,88);
    d(3,1,88);
    if (pending || issued!=1 || !iv[3]) $fatal(1,"mutation raced invalidation");
    ir[3]=1;
    memory(X,22);
    repeat (3) @(negedge clock);
    if (dv[2]) $fatal(1,"AMO returned before write ack");
    memory(X,31,16'hff);
    d(2,6,22,1,3);
    blocked[1]=0;
    accepted(1);
    memory(X+16,999);
    d(1,2,999);
    idle();
  endtask

  // Exercise all natural lanes of both AMO widths. For AND, the AXI
  // operand has already been inverted to match ATOP_CLR semantics.
  task automatic operation(input [5:0] op, input integer offset, input narrow,
                           input [63:0] x, input [63:0] y, input [63:0] answer);
    reg [127:0] old_val, operand, new_val;
    reg [15:0] strobe;
    reg [3:0] size;
    begin
      size=narrow ? 2 : 3;
      old_val={64'b0,x} << (8*offset);
      operand={64'b0,y} << (8*offset);
      new_val={64'b0,answer} << (8*offset);
      strobe=(narrow ? 16'hf : 16'hff) << offset;
      a(2,8,X+offset,4,size,operand,strobe,op);
      memory(X+offset,old_val);
      memory(X+offset,new_val,strobe);
      d(2,8,old_val,1,size);
    end
  endtask
  task automatic atomics;
    integer offset;
    reg narrow;
    begin
      start(6);
      for (integer i=0;i<6;i=i+1) begin
        narrow = i<4;
        offset = narrow ? i*4 : (i-4)*8;
        operation(6'h20,offset,narrow,64'hffffffffffffffff,2,1);
        operation(6'h21,offset,narrow,64'hf0f0,64'hf30,64'hf0c0);
        operation(6'h22,offset,narrow,64'hf0f0,64'hfff,64'hff0f);
        operation(6'h23,offset,narrow,64'hf000,64'hf,64'hf00f);
        operation(6'h24,offset,narrow,-6,5,5);
        operation(6'h25,offset,narrow,-6,5,-6);
        operation(6'h26,offset,narrow,-6,5,-6);
        operation(6'h27,offset,narrow,-6,5,5);
        operation(6'h30,offset,narrow,-6,5,5);
      end
      // Denied reads suppress the write phase. Unsupported atomics
      // cannot be translated to an ordinary load or store.
      a(3,8,X,4,3,123,16'hff,6'h20);
      memory(X,93,0,1);
      d(3,8,0,1,3,0,1);
      a(3,8,X+1,4,3,123,16'hff,6'h20);
      d(3,8,0,1,3,0,1);
      a(3,8,32'h02000000,4,3,123,16'hff,6'h20);
      d(3,8,0,1,3,0,1);
      a(3,8,X,4,3,123,16'hff,6'h28);
      d(3,8,0,1,3,0,1);
      a(3,8,X,4,3,123,16'hff,6'h20);
      memory(X,93);
      memory(X,216,16'hff,1);
      d(3,8,0,1,3,0,1);
      if (issued != 111) $fatal(1,"unexpected atomic bus access");
      idle();
    end
  endtask

  // All ports may use the same local source. Check the full client
  // index in D routing and in directory-directed probe selection.
  task automatic all_clients;
    integer limit;
    reg [3:0] sink;
    begin
      start(8);
      for (integer lo=0;lo<N;lo=lo+DEPTH-1) begin
        limit=lo+DEPTH-1>N ? N : lo+DEPTH-1;
        for (integer h=lo;h<limit;h=h+1) a(h,4'hf,ROM+64*h);
        for (integer h=limit-1;h>=lo;h=h-1) memory(ROM+64*h,500+h);
        for (integer h=lo;h<limit;h=h+1) d(h,4'hf,500+h);
      end
      acquire_line(X,1,1,sink,N-1);
      a(2,6,X);
      probe(X,1,N-1);
      for (integer i=0;i<4;i=i+1) memory(X+16*i,128'hb100+i,16'hffff);
      memory(X,128'hb100);
      d(2,6,128'hb100);
      idle();
    end
  endtask

  // A four-beat dirty release used to monopolize C even with independent,
  // eligible reads. The read must take the next turn after the first beat.
  task automatic contested;
    start(9);
    setup(2,3,Y);
    ca[0]=X;
    co[0]=7;
    cp[0]=1;
    csrc[0]=6;
    cd[0]=128'hf100;
    cv[0]=1;
    @(posedge clock);
    if (!cr[0] || ar[2]) $fatal(1,"expected C to win first");
    @(negedge clock);
    cd[0]=128'hf101;
    @(posedge clock);
    if (!ar[2] || cr[0]) $fatal(1,"eligible A starved by C traffic");
    @(negedge clock);
    av[2]=0;
    for (integer i=1;i<4;i=i+1) begin
      cd[0]=128'hf100+i;
      do @(posedge clock); while (!cr[0]);
      @(negedge clock);
    end
    cv[0]=0;
    memory(Y,92);
    d(2,3,92);
    for (integer i=0;i<4;i=i+1) memory(X+16*i,128'hf100+i,16'hffff);
    d(0,6,0,6,6);
    idle();
  endtask

  initial begin
    contested();
    concurrent_misses();
    full_fabric();
    reservations();
    invalidations();
    atomics();
    release_race();
    late_release();
    if (N>4) all_clients();
    $display("PASS NativeFabric N=%0d depth=%0d, concurrent TL-C, dirty handoff, AMO.W/D and LR/SC",N,DEPTH);
    $finish;
  end
endmodule
