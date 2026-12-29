// External RAM adversary. No progress on one AXI channel may corrupt a
// stalled channel. Every accepted manager tag must retire exactly once.
module test #(parameter integer DEPTH = 8);
  bit clock, reset = 1;
  always #5 clock = !clock;
  initial #500000 $fatal(1, "memory timeout");
  bit io_valid, io_resp_ready;
  bit [31:0] io_address;
  bit [127:0] io_wdata;
  bit [15:0] io_wmask;
  bit [3:0] io_tag;
  wire io_ready, io_resp_valid, io_resp_error, fault;
  wire [3:0] io_resp_tag;
  wire [127:0] io_resp_data;
  bit io_ar_ready, io_aw_ready, io_w_ready, io_r_valid, io_b_valid, io_r_bits_last;
  bit [63:0] io_r_bits_data;
  bit [3:0] io_r_bits_id, io_b_bits_id;
  bit [1:0] io_r_bits_resp, io_b_bits_resp;
  wire io_ar_valid, io_aw_valid, io_w_valid, io_r_ready, io_b_ready, io_w_bits_last;
  wire [31:0] io_ar_bits_addr, io_aw_bits_addr;
  wire [3:0] io_ar_bits_id, io_aw_bits_id;
  wire [63:0] io_w_bits_data;
  wire [7:0] io_w_bits_strb;

`ifdef FC_MEMORY_LOWERED
  NativeMemory dut (.*);
`else
  NativeMemory #(.DEPTH(DEPTH)) dut (.*);
`endif

  wire [35:0] ar = {io_ar_bits_id, io_ar_bits_addr}, aw = {io_aw_bits_id, io_aw_bits_addr};
  wire [72:0] w = {io_w_bits_last, io_w_bits_strb, io_w_bits_data};
  wire [132:0] resp = {io_resp_tag, io_resp_error, io_resp_data};
  bit [35:0] saved_ar, saved_aw;
  bit [72:0] saved_w;
  bit [132:0] saved_resp;
  bit stall_ar, stall_aw, stall_w, stall_resp;
  always @(posedge clock) begin
    if (reset) begin
      if (io_ready || io_resp_valid || io_ar_valid || io_aw_valid || io_w_valid ||
          io_b_ready || io_r_ready) $fatal(1, "active channel in reset");
      {stall_ar,stall_aw,stall_w,stall_resp} <= 0;
    end else begin
      if (stall_ar && (!io_ar_valid || ar !== saved_ar)) $fatal(1, "AR changed");
      if (stall_aw && (!io_aw_valid || aw !== saved_aw)) $fatal(1, "AW changed");
      if (stall_w && (!io_w_valid || w !== saved_w)) $fatal(1, "W changed");
      if (stall_resp && (!io_resp_valid || resp !== saved_resp)) $fatal(1, "response changed");
      stall_ar <= io_ar_valid && !io_ar_ready;
      stall_aw <= io_aw_valid && !io_aw_ready;
      stall_w <= io_w_valid && !io_w_ready;
      stall_resp <= io_resp_valid && !io_resp_ready;
      saved_ar <= ar;
      saved_aw <= aw;
      saved_w <= w;
      saved_resp <= resp;
      if (!io_r_ready || !io_b_ready) $fatal(1, "missing AXI response capacity");
    end
  end

  function automatic [31:0] address(input integer n);
    address = 32'h81000000 + 16*n;
  endfunction
  function automatic [127:0] data(input integer n);
    data = {32'hf1234567, ~n, 32'hcafeabcd, n};
  endfunction
  function automatic [15:0] mask(input integer n);
    mask = 16'(n*7163+123) | 16'h0100;
  endfunction
  function automatic [3:0] tag(input integer n);
    tag = 4'(7*n+9);
  endfunction
  task automatic drive(input integer n, input write_op);
    io_address = address(n) | (n%16);
    io_wdata = data(n);
    io_wmask = write_op ? mask(n) : 0;
    io_tag = tag(n);
  endtask
  task automatic clear;
    reset = 1;
    {io_valid,io_resp_ready,io_ar_ready,io_aw_ready,io_w_ready,io_r_valid,io_b_valid} = '0;
    repeat (2) @(negedge clock);
    reset = 0;
    #1;
    if (io_resp_valid || io_ar_valid || io_aw_valid || io_w_valid || !io_ready || fault)
      $fatal(1, "flush failed");
  endtask
  task automatic request(input integer n, input write_op);
    drive(n, write_op);
    io_valid = 1;
    @(posedge clock);
    if (!io_ready) $fatal(1, "early full");
    @(negedge clock);
    io_valid = 0;
  endtask
  task automatic check_w(input integer n, input high);
    reg [127:0] d;
    reg [15:0] m;
    begin
      d = data(n);
      m = mask(n);
      if (!io_w_valid || w !== {high, high ? m[15:8] : m[7:0], high ? d[127:64] : d[63:0]})
        $fatal(1, "bad W order, last, data or strobe on request %0d", n);
    end
  endtask
  task automatic reply_r(input [3:0] id, input [63:0] value, input last, input [1:0] status);
    {io_r_bits_id,io_r_bits_data,io_r_bits_last,io_r_bits_resp} = {id,value,last,status};
    io_r_valid = 1;
    @(negedge clock);
    io_r_valid = 0;
  endtask

  // Exhaust all credits before accepting addresses. Consume all W beats
  // with AW stalled, and vice versa. Delay every internal response while
  // returning interleaved reads or write responses in reverse order.
  task automatic saturate(input write_op, input w_first);
    integer n, j;
    reg [15:0] issued, returned;
    reg [3:0] ids [0:15];
    reg [127:0] d;
    reg failed;
    begin
      issued = 0;
      returned = 0;
      for (n=0;n<DEPTH;n=n+1) request(n,write_op);
      if (io_ready) $fatal(1, "overflow");
      for (j=0;j<2;j=j+1) begin
        if (write_op && (w_first == (j==0))) begin
          io_w_ready = 1;
          for (n=0;n<2*DEPTH;n=n+1) begin
            @(posedge clock);
            check_w(n/2,n[0]);
            @(negedge clock);
          end
          io_w_ready = 0;
        end else if (write_op || j==0) begin
          io_aw_ready = write_op;
          io_ar_ready = !write_op;
          for (n=0;n<DEPTH;n=n+1) begin
            @(posedge clock);
            ids[n] = write_op ? io_aw_bits_id : io_ar_bits_id;
            if (!(write_op ? io_aw_valid : io_ar_valid) ||
                (write_op ? io_aw_bits_addr : io_ar_bits_addr) !== address(n) ||
                issued[ids[n]] || ids[n] >= DEPTH)
              $fatal(1, "invalid issue or repeated ID");
            issued[ids[n]] = 1;
            @(negedge clock);
          end
          io_aw_ready = 0;
          io_ar_ready = 0;
        end
      end
      if (io_ar_valid || io_aw_valid || io_w_valid || io_resp_valid) $fatal(1,"extra transfer");
      if (!write_op) begin
        for (n=0;n<DEPTH;n=n+1) begin
          d = data(n);
          reply_r(ids[n],d[63:0],0,n==0 ? 2'b10 : 2'b00);
        end
      end
      for (n=DEPTH-1;n>=0;n=n-1) begin
        if (write_op) begin
          io_b_bits_id = ids[n];
          io_b_bits_resp = n==0 ? 2'b11 : 2'b00;
          io_b_valid = 1;
          @(negedge clock);
          io_b_valid = 0;
        end else begin
          d = data(n);
          reply_r(ids[n],d[127:64],1,n==1 ? 2'b11 : 2'b00);
        end
        if (!io_resp_valid || io_resp_tag !== tag(DEPTH-1) || io_ready)
          $fatal(1,"first completion blocked by earlier ID or displaced");
      end
      io_resp_ready = 1;
      for (j=0;j<DEPTH;j=j+1) begin
        @(posedge clock);
        n = (7*(io_resp_tag-9)) & 15;
        failed = n==0 || (!write_op && n==1);
        if (!io_resp_valid || n>=DEPTH || returned[n] || io_resp_error !== failed ||
            io_resp_data !== ((write_op || failed) ? 128'b0 : data(n)))
          $fatal(1, "completion mismatch on %0d",n);
        returned[n] = 1;
        @(negedge clock);
      end
      io_resp_ready = 0;
      if (io_resp_valid || fault) $fatal(1, "extra response or legal AXI error raised fault");
    end
  endtask

  // Independent pseudo-random stalls, interleaved reads and reordered B.
  // Track accepted requests, AXI IDs and retirements separately. The two
  // address streams contain even and odd request numbers respectively.
  localparam integer TOTAL = 1024;
  task automatic mixed;
    integer n, k, j, ra, wa, beats, finished, both, next;
    integer request_id [0:15], owner [0:15];
    reg [31:0] seed;
    reg [15:0] active, live, readable, writable, high, ready;
    reg [127:0] d;
    reg failed;
    begin
      n = 0; ra = 0; wa = 1; beats = 0; finished = 0; both = 0;
      {active,live,readable,writable,high,ready} = '0;
      seed = 32'h6789abcd;
      while (finished < TOTAL) begin
        seed = {seed[30:0], seed[31]^seed[21]^seed[1]^seed[0]};
        {io_ar_ready,io_aw_ready,io_w_ready,io_resp_ready} = seed[7:4];
        io_valid = n<TOTAL && !live[tag(n)];
        drive(n,n[0]);
        io_r_valid = 0;
        io_b_valid = 0;
        for (k=0;k<DEPTH;k=k+1) begin
          j = (k+seed[15:12])%DEPTH;
          next = owner[j];
          if (readable[j] && seed[0]) begin
            io_r_valid = 1;
            io_r_bits_id = j;
            io_r_bits_last = high[j];
            d = data(next);
            io_r_bits_data = high[j] ? d[127:64] : d[63:0];
            io_r_bits_resp = next%13==0 && high[j]==next[1] ? 2'b10 : 2'b00;
          end
          if (writable[j] && next<beats && seed[3]) begin
            io_b_valid = 1;
            io_b_bits_id = j;
            io_b_bits_resp = next%13==0 ? 2'b11 : 2'b00;
          end
        end
        @(posedge clock);
        if (fault || io_resp_valid !== (|ready)) $fatal(1, "lost response");
        if (io_ready !== ($countones(live) < DEPTH)) $fatal(1,"lost credit");
        if (io_resp_valid && io_resp_ready) begin
          j = request_id[io_resp_tag];
          failed = (j%13 == 0);
          if (!live[io_resp_tag] || !ready[io_resp_tag] || io_resp_error !== failed ||
              io_resp_data !== ((j[0] || failed) ? 128'b0 : data(j)))
            $fatal(1, "bad response %0d",j);
          live[io_resp_tag] = 0;
          ready[io_resp_tag] = 0;
          finished = finished + 1;
        end
        if (io_r_valid && io_b_valid) both = both + 1;
        if (io_r_valid) begin
          j = io_r_bits_id;
          high[j] = 1;
          if (io_r_bits_last) begin
            ready[tag(owner[j])] = 1;
            readable[j] = 0;
            active[j] = 0;
          end
        end
        if (io_b_valid) begin
          j = io_b_bits_id;
          ready[tag(owner[j])] = 1;
          writable[j] = 0;
          active[j] = 0;
        end
        if (io_ar_valid && io_ar_ready) begin
          j = io_ar_bits_id;
          if (j>=DEPTH || active[j] || io_ar_bits_addr !== address(ra) || ra>=n)
            $fatal(1, "bad AR order or ID");
          active[j] = 1;
          high[j] = 0;
          readable[j] = 1;
          owner[j] = ra;
          ra = ra + 2;
        end
        if (io_aw_valid && io_aw_ready) begin
          j = io_aw_bits_id;
          if (j>=DEPTH || active[j] || io_aw_bits_addr !== address(wa) || wa>=n)
            $fatal(1, "bad AW order or ID");
          active[j] = 1;
          writable[j] = 1;
          owner[j] = wa;
          wa = wa + 2;
        end
        if (io_w_valid && io_w_ready) begin
          check_w((beats|1),beats[0]);
          beats = beats+1;
        end
        if (io_valid && io_ready) begin
          request_id[io_tag] = n;
          live[io_tag] = 1;
          n = n+1;
        end
        @(negedge clock);
      end
      if (ra!=TOTAL || wa!=TOTAL+1 || beats!=TOTAL || active || live || both==0)
        $fatal(1, "incomplete mixed run, simultaneous R/B=%0d",both);
      {io_ar_ready,io_aw_ready,io_w_ready,io_resp_ready} = '0;
    end
  endtask

  task automatic one_read;
    request(0,0);
    io_ar_ready = 1;
    @(posedge clock);
    if (!io_ar_valid || io_ar_bits_id !== 0) $fatal(1,"expected ID 0");
    @(negedge clock);
    io_ar_ready = 0;
  endtask

  initial begin
    clear();
    saturate(0,0);
    saturate(1,1);
    saturate(1,0);
    mixed();
    // Bogus IDs, wrong channel and malformed bursts set the protocol
    // fault. Only a matching transaction may generate a completion.
    one_read();
    reply_r(15,'1,1,0);
    if (!fault || io_resp_valid) $fatal(1,"wrong read ID accepted");
    io_b_valid = 1;
    io_b_bits_id = 0;
    @(negedge clock);
    io_b_valid = 0;
    if (io_resp_valid) $fatal(1,"B accepted for AR");
    reply_r(0,0,1,0);
    if (!io_resp_valid || !io_resp_error) $fatal(1,"early last");
    clear();
    one_read();
    reply_r(0,0,0,0);
    reply_r(0,0,0,0);
    if (!fault || io_resp_valid) $fatal(1,"missing last");
    reply_r(0,0,1,0);
    if (!io_resp_valid || !io_resp_error) $fatal(1,"failed to drain long burst");
    clear();
    request(0,1);
    request(1,0);
    clear();
    saturate(0,0);
    $display("PASS NativeMemory depth=%0d sectors=%0d",DEPTH,TOTAL+4*DEPTH);
    $finish;
  end
endmodule

// Connect the actual Chisel sector cache to the response merger. RAM
// replies below may correspond to any earlier lookup, including a tag
// whose index aliases the current address.
module test_cache;
  bit clock, reset = 1;
  always #5 clock = !clock;
  initial #5000 $fatal(1,"cache timeout");
  localparam [31:0] A=32'h80000000, B=32'h80000010, C=32'h80000020;
  bit valid, mem_resp_valid, mem_resp_error;
  bit [3:0] tag, mem_resp_tag;
  bit [31:0] address;
  bit [15:0] wmask;
  bit [127:0] mem_resp_data;
  wire platform_ready, error, mem_valid, refill_valid, mem_resp_ready, pause;
  wire [31:0] refill_address;
  wire [127:0] rdata, resp_data;
  wire [3:0] resp_tag;
  wire resp_valid, resp_error;
  wire ready = platform_ready && !pause;
  NativePlatform cache (
    .clock(clock), .reset(reset), .io_valid(valid && !pause), .io_address(address),
    .io_wmask(wmask), .io_ready(platform_ready), .io_error(error), .io_rdata(rdata),
    .io_mem_valid(mem_valid), .io_mem_ready(1'b1), .io_mem_error(1'b0),
    .io_mem_rdata(mem_resp_data), .io_refill_valid(refill_valid), .io_refill_address(refill_address),
    .io_device_valid(), .io_device_rdata(128'd17), .io_device_error(1'b0)
  );
  NativeResponses arb (.*);

  task automatic issue(input [31:0] a, input [3:0] id, input write_op, input miss);
    address = a;
    tag = id;
    wmask = write_op;
    valid = 1;
    #1;
    if (!ready || mem_valid !== miss) $fatal(1,"bad lookup %h",a);
    @(negedge clock);
    valid = 0;
  endtask
  task automatic check_response(input [3:0] id, input [127:0] value, input err);
    if (!resp_valid || {resp_tag,resp_data,resp_error} !== {id,value,err})
      $fatal(1,"unexpected tagged response %h, want %h",resp_tag,id);
  endtask
  task automatic reply(input [3:0] id, input [31:0] sector,
                       input [127:0] value, input err, input refill);
    mem_resp_tag = id;
    mem_resp_data = value;
    mem_resp_error = err;
    mem_resp_valid = 1;
    #1;
    if (!mem_resp_ready || refill_valid !== refill || (refill && refill_address !== sector))
      $fatal(1,"unexpected refill %h for tag %h",refill_address,id);
    check_response(id,value,err);
    @(negedge clock);
    mem_resp_valid = 0;
  endtask
  task automatic hit(input [31:0] a, input [127:0] value);
    issue(a,7,0,0);
    #1;
    check_response(7,value,0);
    @(negedge clock);
  endtask
  initial begin
    repeat (2) @(negedge clock);
    reset = 0;
    issue(A+8,5,0,1);
    issue(B+4,3,0,1);
    issue(C,2,0,1);
    reply(3,B,33,0,1);
    fork
      issue(B,8,0,0);
      reply(5,A,55,0,1);
    join
    // Hold the memory return while a local hit retires. No additional
    // local request may starve this refill.
    mem_resp_valid = 1;
    mem_resp_tag = 2;
    mem_resp_data = 22;
    valid = 1;
    tag = 9;
    address = 32'h02000000;
    #1;
    if (!pause || mem_resp_ready || refill_valid || ready) $fatal(1,"missing collision stall");
    check_response(8,33,0);
    @(negedge clock);
    #1;
    if (pause || !mem_resp_ready || !refill_valid || !ready) $fatal(1,"stalled refill");
    check_response(2,22,0);
    @(negedge clock);
    mem_resp_valid = 0;
    valid = 0;
    #1;
    check_response(9,17,0);
    @(negedge clock);
    hit(A,55);
    hit(B,33);
    hit(C,22);

    // A write kills the matching entry while a different index fills.
    issue(A+48,4,0,1);
    fork
      issue(B,6,1,1);
      reply(4,A+48,44,0,1);
    join
    reply(6,B,0,0,0);
    hit(A+48,44);
    issue(B,0,0,1);
    reply(0,B,0,1,0);
    issue(B,1,0,1);
    // An aliased tag may still fill. A write to the *same* sector wins.
    fork
      issue(B,6,1,1);
      reply(1,B,11,0,1);
    join
    reply(6,B,0,0,0);
    issue(B,1,0,1);
    reply(1,B,111,0,1);
    issue(B+256,10,0,1);
    fork
      issue(B,6,1,1);
      reply(10,B+256,1010,0,1);
    join
    reply(6,B,0,0,0);
    hit(B+256,1010);
    issue(B,1,0,1);
    $display("PASS NativeResponses out-of-order cache fills, write hazards, hit fairness");
    $finish;
  end
endmodule
