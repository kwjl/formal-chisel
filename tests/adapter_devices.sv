// Test dense contexts with machine-only CPUs before, after and between
// supervisor-capable CPUs. The test driver supplies DTS-derived IRQ masks.
module test;
  bit clock, reset = 1, external_irq;
  bit valid;
  bit [31:0] address;
  bit [127:0] wdata;
  bit [15:0] wmask;
  wire [4:0] msip, mtip, meip, seip;
  wire [127:0] rdata;
  wire error;
  always #5 clock = !clock;

  NativeDevices #(.N(5), .SUPERVISOR_MASK(5'b01010)) devices (.*);

  task automatic store(input [31:0] addr, input [31:0] data, input [3:0] lanes = 4'hf);
    begin
      valid = 1;
      address = addr;
      wmask = {12'd0, lanes} << addr[3:0];
      wdata = {4{data}};
      @(negedge clock);
      if (error) $fatal(1, "store error %h", addr);
      valid = 0;
      wmask = 0;
    end
  endtask

  task automatic claim(input integer ctx);
    valid = 1;
    address = 'h0c200004 + 4096*ctx;
    #1;
    if (error || rdata[63:32] !== 1) $fatal(1, "context %d claim error", ctx);
    @(negedge clock);
    valid = 0;
    if ({seip, meip} !== 0) $fatal(1, "interrupt still pending after claim");
  endtask

  integer c;
  reg [9:0] expected;
  initial begin
    repeat (3) @(negedge clock);
    reset = 0;
    store('h02000010, 1);
    if (msip !== 5'b10000) $fatal(1, "CLINT mapped to incorrect hart");
    store('h0c000004, 1);
    for (c=0; c<7; c=c+1) begin
      if (!$value$plusargs($sformatf("ctx%0d=%%d", c), expected))
        $fatal(1, "missing interrupt context %d", c);
      store('h0c002000 + 128*c, 2);
      external_irq = 1;
      @(negedge clock);
      external_irq = 0;
      if ({seip, meip} !== expected) $fatal(1, "context %d delivered to wrong hart", c);
      claim(c);
      // WSTRB selects which bytes of the completion ID are meaningful.
      // The enabled 0xbe makes the ID invalid until its lane is disabled.
      external_irq = 1;
      store('h0c200004 + 4096*c, 32'hdeadbe01, 4'b0011);
      @(negedge clock);
      if ({seip, meip} !== 0) $fatal(1, "completion ignored an enabled byte");
      store('h0c200004 + 4096*c, 32'hdeadbe01, 4'b0001);
      @(negedge clock);
      external_irq = 0;
      if ({seip, meip} !== expected) $fatal(1, "completion used a disabled byte");
      claim(c);
      store('h0c200004 + 4096*c, 1);
      store('h0c002000 + 128*c, 0);
    end
    $display("PASS mixed CLINT and PLIC enable, delivery, claim and completion");
    $finish;
  end
endmodule
