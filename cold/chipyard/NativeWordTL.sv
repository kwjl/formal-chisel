// One blocking 32-bit CPU port to one uncached TileLink client. The CPU
// holds valid, word address, byte enables and write data until completion.
// Byte enables are relative to the word. An all-zero mask means read.
module NativeWordTL(
  input wire clock,
  input wire reset,
  input wire io_valid,
  input wire [31:0] io_address,
  input wire [31:0] io_wdata,
  input wire [3:0] io_wmask,
  output wire io_ready,
  output wire [31:0] io_rdata,
  output wire io_error,

  input wire auto_buffer_out_a_ready,
  output wire auto_buffer_out_a_valid,
  output wire [2:0] auto_buffer_out_a_bits_opcode,
  output wire [2:0] auto_buffer_out_a_bits_param,
  output wire [3:0] auto_buffer_out_a_bits_size,
  output wire [3:0] auto_buffer_out_a_bits_source,
  output wire [31:0] auto_buffer_out_a_bits_address,
  output wire [15:0] auto_buffer_out_a_bits_mask,
  output wire [127:0] auto_buffer_out_a_bits_data,
  output wire auto_buffer_out_a_bits_corrupt,
  output wire auto_buffer_out_d_ready,
  input wire auto_buffer_out_d_valid,
  input wire [2:0] auto_buffer_out_d_bits_opcode,
  input wire [1:0] auto_buffer_out_d_bits_param,
  input wire [3:0] auto_buffer_out_d_bits_size,
  input wire [3:0] auto_buffer_out_d_bits_source,
  input wire [3:0] auto_buffer_out_d_bits_sink,
  input wire auto_buffer_out_d_bits_denied,
  input wire [127:0] auto_buffer_out_d_bits_data,
  input wire auto_buffer_out_d_bits_corrupt
);
  localparam [2:0] GET = 4, PUT_PARTIAL = 1, ACCESS_ACK = 0, ACCESS_DATA = 1;
  reg pending;
  wire write = |io_wmask;
  wire aligned = io_address[1:0] == 2'b00;
  wire request = !reset && io_valid && !pending;
  wire [3:0] mask = write ? io_wmask : 4'hf;
  assign auto_buffer_out_a_valid = request && aligned;
  assign auto_buffer_out_a_bits_opcode = write ? PUT_PARTIAL : GET;
  assign auto_buffer_out_a_bits_param = 3'd0;
  assign auto_buffer_out_a_bits_size = 4'd2;
  assign auto_buffer_out_a_bits_source = 4'd0;
  assign auto_buffer_out_a_bits_address = io_address;
  assign auto_buffer_out_a_bits_mask = {12'b0, mask} << {io_address[3:2], 2'b00};
  assign auto_buffer_out_a_bits_data = {4{io_wdata}};
  assign auto_buffer_out_a_bits_corrupt = 1'b0;

  // A and D can transfer together. A combinational manager may gate
  // A.ready on D.ready, so advertise D readiness before A is accepted.
  // In the delayed case suppress duplicate requests until D returns.
  wire accepted = auto_buffer_out_a_valid && auto_buffer_out_a_ready;
  assign auto_buffer_out_d_ready = !reset && (pending || auto_buffer_out_a_valid);
  wire response = !reset && (pending || accepted) && auto_buffer_out_d_valid;
  always @(posedge clock) begin
    if (reset || response) pending <= 1'b0;
    else if (accepted) pending <= 1'b1;
  end

  // AccessAck[Data] does not allocate a sink. Only the A source, size
  // and operation are relevant when matching each returning D message.
  wire failed = auto_buffer_out_d_bits_denied || auto_buffer_out_d_bits_corrupt ||
                auto_buffer_out_d_bits_source != 0 || auto_buffer_out_d_bits_size != 2 ||
                auto_buffer_out_d_bits_param != 0 ||
                auto_buffer_out_d_bits_opcode != (write ? ACCESS_ACK : ACCESS_DATA);
  assign io_ready = response || (request && !aligned);
  assign io_error = (response && failed) || (request && !aligned);
  assign io_rdata = auto_buffer_out_d_bits_data[32 * io_address[3:2] +: 32];
endmodule
