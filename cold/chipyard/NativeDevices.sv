// CLINT and a single-source PLIC. One 128-bit beat per MMIO transaction.
// The byte address selects side effects. Read data and strobes use bus lanes.
module NativeDevices #(
  parameter integer N = 1,
  parameter integer SUPERVISOR = 0,
  parameter [N-1:0] SUPERVISOR_MASK = {N{SUPERVISOR != 0}}
)(
  input wire clock, reset, external_irq,
  output wire [N-1:0] msip, mtip, meip, seip,
  input wire valid,
  input wire [31:0] address,
  input wire [127:0] wdata,
  input wire [15:0] wmask,
  output reg [127:0] rdata,
  output wire error
);
  // Match the PLIC interrupts-extended list in the device tree. Each
  // hart contributes a machine context and optionally a supervisor context.
  function automatic integer contexts_before(input integer count);
    integer k;
    begin
      contexts_before = count;
      for (k=0; k<count; k=k+1)
        if (SUPERVISOR_MASK[k]) contexts_before = contexts_before + 1;
    end
  endfunction
  localparam integer C = contexts_before(N);
  wire [31:0] base = {address[31:4], 4'b0};
  wire write = valid && |wmask;
  wire read = valid && !write;
  wire clint = address[31:16] == 16'h0200;
  wire plic = address[31:26] == 6'h03;
  assign error = valid && !(clint || plic);

  reg [N-1:0] software_irq;
  reg [63:0] mtime, compare_time [0:N-1];
  reg [C-1:0] enabled;
  reg [2:0] threshold [0:C-1];
  reg [2:0] irq_priority;
  reg pending, in_service;
  wire [C-1:0] claim, complete, interrupt_out;
  wire [127:0] byte_mask;
  genvar b, h, c;
  generate
    for (b=0; b<16; b=b+1)
      assign byte_mask[b*8+:8] = {8{wmask[b]}};
    for (h=0; h<N; h=h+1) begin : hart
      localparam integer lane = 8*(h%2);
      localparam integer word = 4*(h%4);
      localparam integer machine = contexts_before(h);
      assign msip[h] = software_irq[h];
      assign mtip[h] = mtime >= compare_time[h];
      assign meip[h] = interrupt_out[machine];
      if (SUPERVISOR_MASK[h])
        assign seip[h] = interrupt_out[machine+1];
      else
        assign seip[h] = 1'b0;
      always @(posedge clock) begin
        if (reset) begin
          software_irq[h] <= 0;
          compare_time[h] <= ~64'd0;
        end else begin
          if (write && base == 32'h02000000 + 16*(h/4) && wmask[word])
            software_irq[h] <= wdata[8*word];
          if (write && base == 32'h02004000 + 16*(h/2))
            compare_time[h] <= (compare_time[h] & ~byte_mask[8*lane+:64]) |
                               (wdata[8*lane+:64] & byte_mask[8*lane+:64]);
        end
      end
    end
    for (c=0; c<C; c=c+1) begin : context_registers
      localparam [31:0] context_base = 32'h0c200000 + 4096*c;
      assign interrupt_out[c] = pending && enabled[c] && irq_priority > threshold[c];
      // Claim uses enabled priorities independently of the interrupt threshold.
      assign claim[c] = read && address == context_base + 4 &&
                        pending && enabled[c] && |irq_priority;
      // Unstrobed bytes of a partial write carry arbitrary data.
      assign complete[c] = write && base == context_base && wmask[4] &&
                           (wdata[63:32] & byte_mask[63:32]) == 32'd1 && enabled[c];
      always @(posedge clock) begin
        if (reset) begin
          enabled[c] <= 0;
          threshold[c] <= 0;
        end else if (write && wmask[0]) begin
          if (base == 32'h0c002000 + 128*c) enabled[c] <= wdata[1];
          if (base == context_base) threshold[c] <= wdata[2:0];
        end
      end
    end
  endgenerate

  always @(posedge clock) begin
    if (reset) begin
      mtime <= 0;
      irq_priority <= 0;
      pending <= 0;
      in_service <= 0;
    end else begin
      if (write && base == 32'h0200bff0 && |wmask[15:8])
        mtime <= (mtime & ~byte_mask[127:64]) | (wdata[127:64] & byte_mask[127:64]);
      else mtime <= mtime + 1;
      if (write && base == 32'h0c000000 && wmask[4]) irq_priority <= wdata[34:32];
      if (external_irq && !in_service) pending <= 1;
      if (|claim) begin
        pending <= 0;
        in_service <= 1;
      end else if (|complete) in_service <= 0;
    end
  end
  integer i;
  always @* begin
    rdata = 0;
    for (i=0; i<N; i=i+1) begin
      if (base == 32'h02000000 + 16*(i/4)) rdata[32*(i%4)] = msip[i];
      if (base == 32'h02004000 + 16*(i/2)) rdata[64*(i%2)+:64] = compare_time[i];
    end
    if (base == 32'h0200bff0) rdata[127:64] = mtime;
    if (base == 32'h0c000000) rdata[34:32] = irq_priority;
    if (base == 32'h0c001000) rdata[1] = pending;
    for (i=0; i<C; i=i+1) begin
      if (base == 32'h0c002000 + 128*i) rdata[1] = enabled[i];
      if (base == 32'h0c200000 + 4096*i) begin
        rdata[2:0] = threshold[i];
        rdata[32] = claim[i];
      end
    end
  end
endmodule
