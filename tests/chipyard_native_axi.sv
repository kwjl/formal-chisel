// Exercise independent AXI handshakes and the blocking 128-bit platform port.
module test;
  reg clock=0, reset=1, ready=0, error=0;
  always #5 clock=~clock;
  wire valid;
  wire [31:0] address;
  wire [127:0] wdata;
  wire [15:0] wmask;
  reg [127:0] rdata={64'h1111,64'h2222};
  reg arvalid=0, awvalid=0, wvalid=0, wlast=0, arlock=0, awlock=0, rready=0, bready=0;
  reg [3:0] arid=3, awid=5;
  reg [63:0] araddr, awaddr, axi_wdata=0;
  reg [7:0] arlen, awlen, wstrb=0;
  reg [2:0] arsize, awsize;
  reg [1:0] arburst, awburst;
  reg [5:0] awatop=0;
  wire arready, awready, wready, rvalid, rlast, bvalid;
  wire [3:0] rid, bid;
  wire [63:0] axi_rdata;
  wire [1:0] rresp, bresp;

  NativeAXI64 dut(.*);
  task tick;
    @(negedge clock);
  endtask
  task start_read(input [63:0] a, input [7:0] len, input [1:0] burst=1, input [2:0] size=3);
    begin
      arvalid=1; araddr=a; arlen=len; arsize=size; arburst=burst;
      #1;
      if (arready !== 1'b1) $fatal(1,"AR stalled");
      tick();
      arvalid=0;
    end
  endtask
  task receive(input [31:0] a, input last, input [1:0] resp=0);
    reg [63:0] expected;
    begin
      ready=0;
      if (resp!=3) begin
        repeat(2) begin
          #1;
          if (valid!==1 || address!==a || wmask!==0 || rvalid!==0)
            $fatal(1,"Read request %h expected %h",address,a);
          tick();
        end
      end else if (valid!==0) $fatal(1,"Rejected read reached memory");
      ready=1;
      error=resp==2;
      expected=resp!=0 ? 64'd0 : a[3] ? rdata[127:64] : rdata[63:0];
      tick();
      rdata=~rdata;
      ready=0; error=0;
      repeat(2) begin
        if (rvalid!==1 || rid!==arid || rresp!==resp || rlast!==last ||
            axi_rdata!==expected || valid!==0)
          $fatal(1,"Read response at %h",a);
        tick();
      end
      rready=1;
      tick();
      rready=0;
    end
  endtask
  task start_write(input [63:0] a, input [7:0] len, input [2:0] size=3);
    begin
      awvalid=1; awaddr=a; awlen=len; awsize=size; awburst=1;
      #1;
      if (awready!==1) $fatal(1,"AW stalled");
      tick();
      awvalid=0;
    end
  endtask
  task write_beat(input [31:0] a, input last, input [7:0] mask, input skip=0, input fail=0);
    begin
      ready=0;
      wvalid=1; wstrb=mask; wlast=last;
      axi_wdata=64'h1234abcd00000000 | {32'b0,a};
      if (!skip) repeat(2) begin
        #1;
        if (valid!==1 || address!==a || wmask!==(a[3] ? {mask,8'b0} : {8'b0,mask}) ||
            wdata!=={2{axi_wdata}} || wready!==0 || bvalid!==0)
          $fatal(1,"Write beat %h, expected %h",address,a);
        tick();
      end
      ready=!skip; error=fail;
      #1;
      if (wready!==1 || valid!==!skip) $fatal(1,"Incorrect write acceptance");
      tick();
      wvalid=0; ready=0; error=0;
    end
  endtask
  task response(input [1:0] resp);
    begin
      repeat(2) begin
        if (valid!==0 || bvalid!==1 || bresp!==resp || bid!==awid)
          $fatal(1,"B response expected %h got %h",resp,bresp);
        tick();
      end
      bready=1;
      tick();
      bready=0;
    end
  endtask

  initial begin
    repeat (3) tick();
    reset=0;
    start_read('h80000100,3);
    receive('h80000100,0); receive('h80000108,0,2);
    receive('h80000110,0); receive('h80000118,1);
    start_read('h80000118,3,2); // WRAP
    receive('h80000118,0); receive('h80000100,0);
    receive('h80000108,0); receive('h80000110,1);
    start_read('h80000100,1,0); // FIXED
    receive('h80000100,0); receive('h80000100,1);
    start_read('h80000ff8,1); // crosses 4 KiB
    receive(0,0,3); receive(0,1,3);
    start_read('h80000000,0,1,4); // wider than AXI bus
    receive(0,1,3);
    // W before AW must not handshake until an address is committed.
    wvalid=1; wstrb='hff; wlast=0; axi_wdata=64'h1234abcd80000100;
    tick();
    if (wready!==0 || valid!==0) $fatal(1,"Accepted W without AW");
    start_write('h80000100,2);
    write_beat('h80000100,0,'hff);
    write_beat('h80000108,0,'h0f);
    write_beat('h80000110,1,'hff);
    response(0);
    start_write('h80000100,1);
    write_beat('h80000100,0,'hff,0,1); // error retained until B
    write_beat('h80000108,1,'hff);
    response(2);
    start_write('h8000010c,0,2);
    write_beat('h8000010c,1,'hf0);
    response(0);
    start_write('h8000010c,0,2);
    write_beat('h8000010c,1,'h0f,1); // illegal strobe
    response(2);
    start_write('h0c200004,0,2);
    write_beat('h0c200004,1,0,1); // no read of PLIC claim
    response(0);
    start_write(64'h180000100,1);
    write_beat(0,0,'hff,1); write_beat(0,1,'hff,1);
    response(3);
    start_write('h80000100,1);
    write_beat('h80000100,1,'hff,1); // early WLAST
    response(2);
    $display("PASS CVA6 AXI bursts, backpressure, strobes, decoding and errors");
    $finish;
  end
endmodule
