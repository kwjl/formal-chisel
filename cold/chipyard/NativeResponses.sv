// Merge one-cycle cache, ROM and MMIO hits with out-of-order RAM replies.
// The manager consumes one response per cycle. If both are ready, retire
// the local result and pause the request port so RAM wins the next cycle.
module NativeResponses (
  input wire clock,
  input wire reset,
  input wire valid,
  input wire ready,
  input wire error,
  input wire mem_valid,
  input wire [31:0] address,
  input wire [15:0] wmask,
  input wire [127:0] rdata,
  input wire [3:0] tag,
  input wire mem_resp_valid,
  input wire [3:0] mem_resp_tag,
  input wire mem_resp_error,
  input wire [127:0] mem_resp_data,
  output wire mem_resp_ready,
  output wire refill_valid,
  output wire [31:0] refill_address,
  output wire pause,
  output wire resp_valid,
  output wire resp_error,
  output wire [3:0] resp_tag,
  output wire [127:0] resp_data
);
  reg local_valid, local_error;
  reg [3:0] local_tag;
  reg [127:0] local_data;
  reg [27:0] sector [0:15];
  reg [15:0] reading;

  assign pause = local_valid && mem_resp_valid;
  assign mem_resp_ready = !reset && !local_valid;
  assign resp_valid = !reset && (local_valid || mem_resp_valid);
  assign resp_error = local_valid ? local_error : mem_resp_error;
  assign resp_tag = local_valid ? local_tag : mem_resp_tag;
  assign resp_data = local_valid ? local_data : mem_resp_data;
  assign refill_valid = mem_resp_valid && mem_resp_ready && !mem_resp_error && reading[mem_resp_tag];
  assign refill_address = {sector[mem_resp_tag], 4'b0};

  // A manager tag remains unique until its matching response transfers.
  // Record the lookup address before the request wires can change.
  always @(posedge clock) begin
    if (reset) local_valid <= 0;
    else begin
      local_valid <= valid && ready && !mem_valid;
      if (valid && ready) begin
        if (mem_valid) begin
          reading[tag] <= !(|wmask);
          sector[tag] <= address[31:4];
        end else begin
          local_tag <= tag;
          local_error <= error;
          local_data <= rdata;
        end
      end
    end
  end
endmodule
