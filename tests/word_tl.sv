// One blocking CPU, one uncached TL edge. The protocol mode exhausts the
// mask/lane combinations. The boot mode substitutes the actual Ibex core.
module test;
  bit clock = 0, reset = 1;
  always #5 clock = !clock;
  logic io_valid;
  logic [31:0] io_address, io_wdata;
  logic [3:0] io_wmask;
  wire io_ready, io_error;
  wire [31:0] io_rdata;
  logic a_ready, d_valid, d_denied, d_corrupt;
  logic [2:0] d_opcode;
  logic [1:0] d_param;
  logic [3:0] d_size, d_source;
  logic [127:0] d_data;
  wire a_valid, a_corrupt, d_ready;
  wire [2:0] a_opcode, a_param;
  wire [3:0] a_size, a_source;
  wire [31:0] a_address;
  wire [15:0] a_mask;
  wire [127:0] a_data;
  NativeWordTL dut (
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

`ifdef FC_IBEX_BOOT
  WordIbex cpu (
    .io_hartid(10'h155), .io_reset_vector(32'h10000),
    .io_msip(1'b0), .io_mtip(1'b0), .io_meip(1'b0), .io_seip(1'b0), .*
  );
  logic [127:0] rom[0:4095], ram[0:1023];
  integer cycles = 0;
  bit waiting_response, first = 1;
  assign a_ready = !waiting_response && cycles % 3 != 0;
  assign d_valid = waiting_response && cycles % 4 != 0;
  assign d_size = 4'd2;
  assign d_source = 4'd0;
  assign d_param = 2'd0;
  assign d_denied = 0;
  assign d_corrupt = 0;
  initial begin
    $readmemh("rom.hex", rom);
    // sw a0,256(t0) / sw a1,260(t0) / lw ra,0(a1) / sw ra,264(t0)
    ram[0] = 128'h1012a423_0005a083_10b2a223_10a2a023;
    // li t2,42 / sw t2,268(t0) / sb t2,257(t0) / lbu t3,257(t0)
    ram[1] = 128'h1012ce03_107280a3_1072a623_02a00393;
    // sw t3,272(t0) / j .
    ram[2] = 128'h0000006f_0000006f_0000006f_11c2a823;
    ram[16] = '1;
    ram[17] = '1;
    // Exercise the asynchronous reset edge before the first active clock.
    reset = 0;
    #1 reset = 1;
    repeat (8) @(negedge clock);
    reset = 0;
  end
  always @(posedge clock) if (!reset) begin
    cycles <= cycles + 1;
    if (cycles == 5000 || io_error) $fatal(1, "CPU timeout or error %h %h %h", io_address, ram[16], ram[17]);
    if (waiting_response && (!io_valid || a_valid || !d_ready))
      $fatal(1, "lost in-flight request");
    if (d_valid && d_ready) waiting_response <= 0;
    if (a_valid && a_ready) begin
      if (first && a_address != 32'h10080) $fatal(1, "bad reset address");
      first <= 0;
      waiting_response <= 1;
      d_opcode <= a_opcode == 4 ? 1 : 0;
      d_data <= a_address[31] ? ram[a_address[13:4]] : rom[a_address[15:4]];
      if (a_opcode == 1) begin
        if (a_address[31:4] == 28'h8000010) begin
          for (integer i = 0; i < 16; i++)
            if (a_mask[i]) ram[16][i*8+:8] <= a_data[i*8+:8];
        end else if (a_address == 32'h80000110 && a_mask == 16'hf) begin
          ram[17][31:0] <= a_data[31:0];
        end else $fatal(1, "unexpected store %h", a_address);
      end
    end
    // Byte store changes the second byte of hart ID 0x155 to 42.
    if (ram[17][31:0] === 32'd42) begin
      if (ram[16] !== {32'd42, 32'hedfe0dd0, 32'h10100, 32'h2a55})
        $fatal(1, "bad boot payload %h", ram[16]);
      $display("PASS Ibex reset, hart ID, ROM, DTB, word and byte traffic over TL");
      $finish;
    end
  end
`else
  task automatic transfer(input integer lane, input logic [3:0] enables,
                          input integer failure, input bit immediate);
    logic [15:0] mask;
    begin
      io_valid = 1;
      io_address = 32'h80000100 + 4 * lane;
      io_wdata = 32'hdeface01;
      io_wmask = enables;
      mask = 0;
      mask[4*lane+:4] = enables == 0 ? 4'hf : enables;
      d_data = 128'hffeeddcc_bbaa9988_77665544_33221100;
      d_denied = failure == 1;
      d_corrupt = failure == 2;
      d_opcode = {2'b00, (enables == 0) != (failure == 3)};
      d_source = failure == 4 ? 1 : 0;
      d_size = failure == 5 ? 4 : 2;
      d_param = failure == 6 ? 1 : 0;
      repeat (2) begin
        #1;
        if ({a_valid, a_corrupt, a_size, a_source, a_param} !== {2'b10, 4'd2, 4'd0, 3'b0} ||
            a_address !== io_address || a_mask !== mask ||
            a_opcode !== (enables == 0 ? 3'd4 : 3'd1) ||
            (enables != 0 && a_data[32*lane+:32] !== io_wdata) ||
            {io_ready, io_error, d_ready} !== 3'b001) $fatal(1, "invalid A or early grant");
        @(negedge clock);
      end
      a_ready = 1;
      if (!immediate) begin
        @(negedge clock);
        repeat (3) begin
          if ({a_valid, io_ready, io_error, d_ready} !== 4'b0001)
            $fatal(1, "A repeated or CPU completed while waiting for D");
          @(negedge clock);
        end
      end
      d_valid = 1;
      #1;
      if ({d_ready, io_ready, a_valid} !== {2'b11, immediate} ||
          io_error !== (failure != 0) || io_rdata !== d_data[32*lane+:32])
        $fatal(1, "wrong completion, failure=%d lane=%d", failure, lane);
      @(negedge clock);
      a_ready = 0;
      d_valid = 0;
      io_valid = 0;
    end
  endtask

  initial begin
    io_valid = 0;
    a_ready = 0;
    d_valid = 0;
    repeat (2) @(negedge clock);
    reset = 0;
    for (integer lane = 0; lane < 4; lane++)
      for (integer mask = 0; mask < 16; mask++)
        transfer(lane, mask[3:0], 0, 0);
    for (integer failure = 0; failure <= 6; failure++) begin
      transfer(3, 0, failure, 1);
      transfer(0, 5, failure, 0);
    end
    io_valid = 1;
    io_address = 32'h102;
    a_ready = 1;
    #1;
    if ({io_ready, io_error, a_valid} !== 3'b110) $fatal(1, "misalignment escaped");
    @(negedge clock);
    io_address = 32'h100;
    @(negedge clock);
    if (!d_ready || a_valid) $fatal(1, "missing outstanding request");
    reset = 1;
    d_valid = 1;
    #1;
    if ({a_valid, d_ready, io_ready, io_error} !== 0) $fatal(1, "active during reset");
    @(negedge clock);
    io_valid = 0;
    reset = 0;
    #1;
    if (d_ready || io_ready) $fatal(1, "unsolicited response accepted");
    d_valid = 0;
    a_ready = 0;
    transfer(1, 0, 0, 0);
    $display("PASS word TL lanes, masks, stalls, immediate response, faults and reset");
    $finish;
  end
`endif
endmodule
