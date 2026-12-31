// Independent power-up states, common stimulus, one instance of the
// 64-hart Large BOOM tile. Compare raw pins even during reset.
module test;
  parameter integer RELEASE_DELAY = 1;
  localparam integer FETCH = 25 + RELEASE_DELAY + 4;
  reg clock = 0;
  integer cycle = 0;
  always #5 clock = ~clock;
  wire reset = cycle < 25;

  reg [63:0] scratch;
  reg read_s, write_m;
  initial begin
    read_s = $test$plusargs("readS");
    write_m = $test$plusargs("writeM");
    if (!$value$plusargs("scratch=%h", scratch))
      $fatal(1, "missing scratch power-up value");
    // The first clock edge is at t=5. Never force or write a later value.
    #1;
    if (read_s)
      dut.core.csr.reg_sscratch = scratch;
    else
      dut.core.csr.reg_mscratch = scratch;
  end

  // Four AccessAckData beats for the 64-byte instruction cache line.
  // Read programs: csrr a0,{m,s}scratch | lui t0,0x2000 | sw a0,0(t0) | j .
  // Write program: li a1,-1 | csrw mscratch,a1 | csrr a0,mscratch |
  //                lui t0,0x2000 | sd a0,0(t0) | j .
  wire d_valid = cycle > FETCH && cycle <= FETCH + 4;
  wire [127:0] first = read_s ? 128'h0000006f_00a2a023_020002b7_14002573 :
                       write_m ? 128'h020002b7_34002573_34059073_fff00593 :
                                 128'h0000006f_00a2a023_020002b7_34002573;
  wire [127:0] data = cycle == FETCH + 1 ? first :
                      cycle == FETCH + 2 && write_m ? 128'h0000006f_0000006f_0000006f_00a2b023 :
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

  // Generated from the same ordered 58-pin ABI as the Lean checker.
  `include "pins.svh"
  always @(posedge clock) begin
    cycle <= cycle + 1;
    if ((^pins) === 1'bx)
      $fatal(1, "unknown BOOM output at cycle %0d", cycle);
    $display("PINS %0d %h", cycle, pins);
    if (cycle == 0) begin
      if ((read_s ? dut.core.csr.reg_sscratch : dut.core.csr.reg_mscratch) !== scratch)
        $fatal(1, "initial scratch mismatch");
    end else if (dut.core.csr.reg_sscratch !== 0 ||
                 ((!write_m || cycle <= FETCH) && dut.core.csr.reg_mscratch !== 0))
      $fatal(1, "scratch failed to clear at cycle %0d", cycle);
    if (d_valid && d_ready !== 1'b1)
      $fatal(1, "fetch response stalled at cycle %0d", cycle);
    if (cycle == FETCH) begin
      if ({a_valid, a_ready, a_corrupt, a_opcode, a_source, a_size, a_address, a_mask} !==
          {3'b110, 3'd4, 4'd8, 4'd6, 32'h80000000, 16'hffff})
        $fatal(1, "unexpected fetch request");
    end else if (cycle == FETCH + (write_m ? 66 : 65)) begin
      if ({a_valid, a_ready, a_corrupt, a_opcode, a_address} !== {3'b110, 3'd0, 32'h02000000})
        $fatal(1, "missing PutFullData at cycle %0d", cycle);
      if (write_m) begin
        if ({a_size, a_mask, a_data[63:0]} !== {4'd3, 16'h00ff, 64'hffffffffffffffff} ||
            dut.core.csr.reg_mscratch !== 64'hffffffffffffffff)
          $fatal(1, "failed mscratch write/readback");
      end else if ({a_size, a_mask, a_data[31:0]} !== {4'd2, 16'h000f, 32'd0})
        $fatal(1, "nonzero post-reset scratch store");
      $display("STORE cycle=%0d data=%016x", cycle, write_m ? a_data[63:0] : {32'd0,a_data[31:0]});
      $finish;
    end else if (!reset && a_valid !== 1'b0)
      $fatal(1, "unexpected request at cycle %0d", cycle);
  end
endmodule
