// Load the scratchpad through its external port. Observe results without
// reaching into the CPU or relying on private instruction tracing signals.
module test;
  reg clock = 0, reset = 1;
  always #5 clock = ~clock;
  reg [31:0] addr, wdata;
  reg [3:0] mask = 0;
  wire [31:0] rdata;
  NativeSystem soc (
    .clock(clock), .reset(reset), .external_irq(1'b1),
    .preload_address(addr), .preload_data(wdata), .preload_mask(mask),
    .preload_rdata(rdata)
  );

  localparam BASE = 32'h80000000;
  task load(input [31:0] offset, input [31:0] word, input [3:0] lanes = 15);
    begin
      addr = BASE + offset;
      mask = lanes;
      wdata = word;
      @(negedge clock);
    end
  endtask
  task check(input [31:0] offset, input [31:0] value);
    begin
      addr = BASE + offset;
      #1;
      if (rdata !== value) $fatal(1, "address %h, expected %h, got %h", addr, value, rdata);
    end
  endtask
  initial begin
    repeat (3) @(negedge clock);
    load('h00, 32'h10a2a023); // save a0 (hart ID) at 0x80000100
    load('h04, 32'h10b2a223); // save a1 (DTB address)
    load('h08, 32'h0005a083); // load DTB magic from ROM
    load('h0c, 32'h1012a423);
    load('h10, 32'h1802a103); // load preloaded masked word
    load('h14, 32'h1022a623);
    load('h18, 32'hffd00193); // li gp,-3
    load('h1c, 32'h183280a3); // sb gp,0x181(t0)
    load('h20, 32'h18329123); // sh gp,0x182(t0)
    load('h24, 32'h1802a203); // lw tp,0x180(t0)
    load('h28, 32'h1042a823);
    load('h2c, 32'h18128203); // lb tp,0x181(t0)
    load('h30, 32'h1042aa23);
    load('h34, 32'h1822d203); // lhu tp,0x182(t0)
    load('h38, 32'h1042ac23);
    load('h3c, 32'h02000337); // CLINT base
    load('h40, 32'h00100393);
    load('h44, 32'h00732023); // set MSIP
    load('h48, 32'h00032403); // read MSIP back
    load('h4c, 32'h1082ae23);
    load('h50, 32'h0c000337);
    load('h54, 32'h00732223); // set PLIC source 1 priority to 1
    load('h58, 32'h0c002337);
    load('h5c, 32'h00200393);
    load('h60, 32'h00732023); // enable PLIC source 1
    load('h64, 32'h0c200337);
    load('h68, 32'h344024f3); // csrr s1,mip
    load('h6c, 32'h1292a023);
    load('h70, 32'h00432403); // read claim
    load('h74, 32'h1282a223);
    load('h78, 32'h00832223); // complete
    load('h7c, 32'h02a00393);
    load('h80, 32'h1272a423); // completion marker
    load('h84, 32'h0000006f);
    load('h180, 32'h12345678);
    load('h180, 32'h00aa0000, 4'b0100);
    load('h128, 0);
    mask = 0;
    reset = 0;
    repeat (1000) begin
      @(negedge clock);
      if (rdata === 42) begin
        check('h100, 0);
        check('h104, 32'h10080);
        check('h108, 32'hedfe0dd0);
        check('h10c, 32'h12aa5678);
        check('h110, 32'hfffdfd78);
        check('h114, -3);
        check('h118, 32'hfffd);
        check('h11c, 1);
        check('h120, 32'h808);
        check('h124, 1);
        check('h40000, 0); // just beyond the 256 KiB window
        $display("PASS ROM, hart ID, DTB, scratchpad, CLINT and PLIC");
        $finish;
      end
    end
    $fatal(1, "No completion marker");
  end
endmodule
