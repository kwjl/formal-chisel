// Run against the standalone CIRCT output or the same module in a system.
module test #(parameter [31:0] INITIAL = 32'h12345678);
  bit clock, valid;
  bit reset = 1;
  bit [11:0] address;
  bit [127:0] wdata;
  bit [15:0] wmask;
  wire [127:0] rdata;
  wire error;
  always #5 clock = ~clock;

  ProductRegister dut (
    .clock(clock), .reset(reset), .io_valid(valid), .io_address(address),
    .io_wdata(wdata), .io_wmask(wmask), .io_rdata(rdata), .io_error(error)
  );

  task automatic access(input bit active, input bit [11:0] offset,
                        input bit [15:0] mask, input bit [31:0] data,
                        input bit fault, input bit [31:0] expected);
    begin
      valid = active;
      address = offset;
      wmask = mask;
      wdata = {96'hffffffffffffffffffffffff, data};
      #1;
      if (error !== fault || rdata !== {96'd0, expected})
        $fatal(1, "offset=%h mask=%h got data=%h error=%b, expected %h error=%b",
               offset, mask, rdata, error, expected, fault);
      @(negedge clock);
    end
  endtask

  bit [31:0] model, payload;
  initial begin
    @(negedge clock);
    reset = 0;
    model = INITIAL;
    access(1, 0, 0, 0, 0, model);
    for (int m = 1; m <= 15; m++) begin
      payload = ~model;
      access(1, 0, m[15:0], payload, 0, 0);
      for (int lane = 0; lane < 4; lane++)
        if (m[lane]) model[lane*8 +: 8] = payload[lane*8 +: 8];
      access(1, 0, 0, 0, 0, model);
    end
    // Stray requests and malformed masks must leave the entire word intact.
    access(0, 0, 15, ~model, 0, 0);
    access(0, 12'hfff, 0, 0, 0, 0);
    access(1, 1, 0, 0, 0, model);
    access(1, 4, 15, ~model, 1, 0);
    access(1, 12'hfff, 0, 0, 1, 0);
    access(1, 0, 16'h8011, ~model, 1, 0);
    access(1, 0, 0, 0, 0, model);
    access(1, 0, 15, ~INITIAL, 0, 0);
    access(1, 0, 0, 0, 0, ~INITIAL);
    reset = 1;
    access(1, 0, 15, ~INITIAL, 0, 0);
    reset = 0;
    access(1, 0, 0, 0, 0, INITIAL);
    $display("PASS ProductRegister initial=%h masks, faults and reset", INITIAL);
    $finish;
  end
endmodule
