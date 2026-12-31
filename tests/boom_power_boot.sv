// A fixed program for the 64-hart Large BOOM tile, one hart under test.
// The only variation is the initial content of the architectural mscratch
// register. No stimulus depends on it or on the DUT's responses.
module test;
  reg clock = 0;
  integer cycle = 0;
  always #5 clock = ~clock;
  wire reset = cycle < 25;

  reg [63:0] scratch;
  initial begin
    if (!$value$plusargs("scratch=%h", scratch))
      $fatal(1, "missing mscratch power-up value");
    // The first clock edge is at t=5. Never force or write a later value.
    #1 dut.core.csr.reg_mscratch = scratch;
  end

  // Get at cycle 29, four AccessAckData beats for the 64-byte cache line.
  // csrr a0,mscratch | lui t0,0x2000 | sw a0,0(t0) | j .
  wire d_valid = cycle >= 30 && cycle < 34;
  wire [127:0] data = cycle == 30 ? 128'h0000006f_00a2a023_020002b7_34002573 :
                      d_valid ? {4{32'h0000006f}} : 128'd0;
  wire d_ready, a_valid, a_corrupt;
  wire a_ready = !d_valid;
  wire [2:0] a_opcode;
  wire [3:0] a_size, a_source;
  wire [31:0] a_address;
  wire [15:0] a_mask;
  wire [127:0] a_data;

  BoomTile dut(
    .clock(clock), .reset(reset),
    .auto_hartid_in(10'd0), .auto_reset_vector_in(32'h80000000),
    .auto_int_local_in_3_0(1'd0), .auto_int_local_in_2_0(1'd0),
    .auto_int_local_in_1_0(1'd0), .auto_int_local_in_1_1(1'd0), .auto_int_local_in_0_0(1'd0),
    .auto_buffer_out_a_ready(a_ready), .auto_buffer_out_a_valid(a_valid),
    .auto_buffer_out_a_bits_address(a_address), .auto_buffer_out_a_bits_size(a_size),
    .auto_buffer_out_a_bits_opcode(a_opcode), .auto_buffer_out_a_bits_source(a_source),
    .auto_buffer_out_a_bits_data(a_data), .auto_buffer_out_a_bits_mask(a_mask),
    .auto_buffer_out_a_bits_corrupt(a_corrupt),
    .auto_buffer_out_b_valid(1'd0), .auto_buffer_out_b_bits_opcode(3'd0),
    .auto_buffer_out_b_bits_param(2'd0), .auto_buffer_out_b_bits_size(4'd0),
    .auto_buffer_out_b_bits_source(4'd0), .auto_buffer_out_b_bits_address(32'd0),
    .auto_buffer_out_b_bits_mask(16'd0), .auto_buffer_out_b_bits_data(128'd0),
    .auto_buffer_out_b_bits_corrupt(1'd0), .auto_buffer_out_c_ready(1'd1),
    .auto_buffer_out_d_valid(d_valid), .auto_buffer_out_d_ready(d_ready),
    .auto_buffer_out_d_bits_opcode(d_valid ? 3'd1 : 3'd0),
    .auto_buffer_out_d_bits_size(d_valid ? 4'd6 : 4'd0),
    .auto_buffer_out_d_bits_source(d_valid ? 4'd8 : 4'd0),
    .auto_buffer_out_d_bits_param(2'd0), .auto_buffer_out_d_bits_sink(4'd0),
    .auto_buffer_out_d_bits_denied(1'd0), .auto_buffer_out_d_bits_data(data),
    .auto_buffer_out_d_bits_corrupt(1'd0), .auto_buffer_out_e_ready(1'd1)
  );

  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (dut.core.csr.reg_mscratch !== scratch)
      $fatal(1, "mscratch changed at cycle %0d", cycle);
    if (d_valid && d_ready !== 1'b1)
      $fatal(1, "fetch response stalled at cycle %0d", cycle);
    if (cycle == 29) begin
      if ({a_valid, a_ready, a_corrupt, a_opcode, a_source, a_size, a_address, a_mask} !==
          {3'b110, 3'd4, 4'd8, 4'd6, 32'h80000000, 16'hffff})
        $fatal(1, "unexpected fetch request");
    end else if (cycle == 94) begin
      // Check the selected bytes of an accepted PutFullData.
      if ({a_valid, a_ready, a_corrupt, a_opcode, a_size, a_address, a_mask} !==
          {3'b110, 3'd0, 4'd2, 32'h02000000, 16'h000f} || a_data[31:0] !== scratch[31:0])
        $fatal(1, "missing or incorrect store at cycle %0d", cycle);
      $display("STORE cycle=%0d data=%08x", cycle, a_data[31:0]);
      $finish;
    end else if (!reset && a_valid !== 1'b0)
      $fatal(1, "unexpected request at cycle %0d", cycle);
  end
endmodule
