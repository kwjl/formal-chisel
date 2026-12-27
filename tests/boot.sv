// BOOM v4 starts at 0x80000000. A tiny TileLink responder supplies one
// instruction cache line at a time. The program jumps to a page selected by
// mhartid, so a missing high bit in the CSR path changes the observed fetch.
module boot;
  reg clock = 0, reset = 1;
  reg [9:0] id;
  integer cycle = 0;
  initial if (!$value$plusargs("id=%d", id)) $fatal(1, "missing +id");
  always #5 clock = ~clock;

  wire valid, ready;
  wire [31:0] address;
  wire [3:0] source, size;
  wire [2:0] opcode;
  reg [2:0] beat = 0;
  reg [3:0] reply = 0;
  reg program_line = 0;
  reg fetched = 0;
  wire responding = beat != 0;
  wire [31:0] target = 32'h80001000 + {10'b0, id, 12'b0};

  // csrr x1, mhartid
  // slli x1, x1, 12
  // auipc x2, 1
  // add x2, x2, x1
  // jalr x0, -8(x2)
  // jal x0, 0
  wire [127:0] payload =
    program_line && beat == 1 ? {32'h00110133,32'h00001117,32'h00c09093,32'hf14020f3} :
    program_line && beat == 2 ? {32'h00000013,32'h00000013,32'h0000006f,32'hff810067} :
    {4{32'h00000013}};

  BoomTile dut (
    .clock(clock), .reset(reset), .auto_hartid_in(id),
    .auto_reset_vector_in(32'h80000000),
    .auto_int_local_in_3_0(1'b0), .auto_int_local_in_2_0(1'b0),
    .auto_int_local_in_1_0(1'b0), .auto_int_local_in_1_1(1'b0), .auto_int_local_in_0_0(1'b0),
    .auto_buffer_out_a_ready(!responding), .auto_buffer_out_a_valid(valid),
    .auto_buffer_out_a_bits_address(address), .auto_buffer_out_a_bits_opcode(opcode),
    .auto_buffer_out_a_bits_source(source), .auto_buffer_out_a_bits_size(size),
    .auto_buffer_out_b_valid(1'b0), .auto_buffer_out_b_bits_opcode(3'd0),
    .auto_buffer_out_b_bits_param(2'd0), .auto_buffer_out_b_bits_size(4'd0),
    .auto_buffer_out_b_bits_source(4'd0), .auto_buffer_out_b_bits_address(32'd0),
    .auto_buffer_out_b_bits_mask(16'd0), .auto_buffer_out_b_bits_data(128'd0),
    .auto_buffer_out_b_bits_corrupt(1'b0), .auto_buffer_out_c_ready(1'b1),
    .auto_buffer_out_e_ready(1'b1), .auto_buffer_out_d_valid(responding),
    .auto_buffer_out_d_ready(ready), .auto_buffer_out_d_bits_opcode(3'd1),
    .auto_buffer_out_d_bits_param(2'd0), .auto_buffer_out_d_bits_size(4'd6),
    .auto_buffer_out_d_bits_source(reply), .auto_buffer_out_d_bits_sink(4'd0),
    .auto_buffer_out_d_bits_denied(1'b0), .auto_buffer_out_d_bits_data(payload),
    .auto_buffer_out_d_bits_corrupt(1'b0)
  );

  always @(posedge clock) begin
    cycle <= cycle + 1;
    if (cycle == 24) reset <= 0;
    if (!reset && valid && !responding) begin
      if (opcode !== 4 || size !== 6)
        $fatal(1, "expected a TileLink Get for 64 bytes");
      reply <= source;
      program_line <= address == 32'h80000000;
      beat <= 1;
      if (address == 32'h80000000) fetched <= 1;
      if (address == target && fetched) begin
        $display("PASS: BOOM mhartid=%0d fetched %h at cycle %0d", id, address, cycle);
        $finish;
      end
    end
    if (responding && ready) beat <= beat == 4 ? 0 : beat + 1;
    if (cycle == 250) $fatal(1, "BOOM never fetched %h", target);
  end
endmodule
