// Split-phase 128-bit sectors to AXI4 INCR bursts of two 64-bit beats.
// DEPTH is 2, 4, 8 or 16. The manager orders conflicting line accesses.
// Each accepted sector owns an AXI ID and its entire response buffer
// until the manager accepts the tagged completion.
module NativeMemory #(
  parameter integer DEPTH = 8
) (
  input wire clock,
  input wire reset,
  input wire io_valid,
  output wire io_ready,
  input wire [31:0] io_address,
  input wire [127:0] io_wdata,
  input wire [15:0] io_wmask,
  input wire [3:0] io_tag,
  output wire io_resp_valid,
  input wire io_resp_ready,
  output wire [3:0] io_resp_tag,
  output wire [127:0] io_resp_data,
  output wire io_resp_error,
  output reg fault,

  input wire io_aw_ready,
  output wire io_aw_valid,
  output wire [31:0] io_aw_bits_addr,
  output wire [3:0] io_aw_bits_id,
  input wire io_w_ready,
  output wire io_w_valid,
  output wire [63:0] io_w_bits_data,
  output wire [7:0] io_w_bits_strb,
  output wire io_w_bits_last,
  output wire io_b_ready,
  input wire io_b_valid,
  input wire [3:0] io_b_bits_id,
  input wire [1:0] io_b_bits_resp,
  input wire io_ar_ready,
  output wire io_ar_valid,
  output wire [31:0] io_ar_bits_addr,
  output wire [3:0] io_ar_bits_id,
  output wire io_r_ready,
  input wire io_r_valid,
  input wire [3:0] io_r_bits_id,
  input wire [63:0] io_r_bits_data,
  input wire [1:0] io_r_bits_resp,
  input wire io_r_bits_last
);
  localparam integer PTR = $clog2(DEPTH);
  function automatic [PTR-1:0] index_of(input [DEPTH-1:0] onehot);
    integer i;
    begin
      index_of = '0;
      for (i = 0; i < DEPTH; i = i + 1)
        if (onehot[i]) index_of = PTR'(i);
    end
  endfunction

  reg [DEPTH-1:0] live, writing, addr_sent, data_sent, upper, done, failed;
  reg [3:0] tag [0:DEPTH-1];
  reg [27:0] sector [0:DEPTH-1];
  reg [15:0] mask [0:DEPTH-1];
  reg [127:0] payload [0:DEPTH-1];
  reg [63:0] low_data [0:DEPTH-1], high_data [0:DEPTH-1];

  wire [DEPTH-1:0] available = ~live;
  wire [PTR-1:0] slot = index_of(available & -available);
  assign io_ready = !reset && |available;
  wire push = io_valid && io_ready;

  // Push one ID into the appropriate ring. The wrap bit distinguishes
  // full and empty. Both AW and W traverse the write ring in FIFO order,
  // independently, so W can precede AW and an entire burst stays together.
  reg [PTR-1:0] reads [0:DEPTH-1], writes [0:DEPTH-1];
  reg [PTR:0] read_tail, write_tail, ar_head, aw_head, w_head;
  reg second;
  wire [PTR-1:0] ar = reads[ar_head[PTR-1:0]];
  wire [PTR-1:0] aw = writes[aw_head[PTR-1:0]];
  wire [PTR-1:0] w = writes[w_head[PTR-1:0]];
  assign io_ar_valid = !reset && ar_head != read_tail;
  assign io_ar_bits_addr = {sector[ar], 4'b0};
  assign io_ar_bits_id = 4'(ar);
  assign io_aw_valid = !reset && aw_head != write_tail;
  assign io_aw_bits_addr = {sector[aw], 4'b0};
  assign io_aw_bits_id = 4'(aw);
  assign io_w_valid = !reset && w_head != write_tail;
  assign io_w_bits_data = second ? payload[w][127:64] : payload[w][63:0];
  assign io_w_bits_strb = second ? mask[w][15:8] : mask[w][7:0];
  assign io_w_bits_last = second;

  // R and B may complete different requests together. Read assembly and
  // error state are per ID, allowing arbitrary interleaving between IDs.
  assign io_r_ready = !reset;
  assign io_b_ready = !reset;
  wire [PTR-1:0] r = io_r_bits_id[PTR-1:0];
  wire [PTR-1:0] b = io_b_bits_id[PTR-1:0];
  wire match_r = io_r_bits_id == 4'(r) && live[r] && !writing[r] && addr_sent[r] && !done[r];
  wire match_b = io_b_bits_id == 4'(b) && live[b] && writing[b] && addr_sent[b] && data_sent[b] && !done[b];

  // Round-robin among completed IDs. Once a response is presented, later
  // AXI completions cannot displace it while the manager is stalled.
  reg [DEPTH-1:0] priority_mask, held;
  wire [DEPTH-1:0] eligible = done & priority_mask;
  wire [DEPTH-1:0] candidates = |eligible ? eligible : done;
  wire [DEPTH-1:0] winner = |held ? held : candidates & -candidates;
  wire [PTR-1:0] ret = index_of(winner);
  assign io_resp_valid = !reset && |done;
  assign io_resp_tag = tag[ret];
  assign io_resp_error = failed[ret];
  assign io_resp_data = (writing[ret] || failed[ret]) ? 128'b0 : {high_data[ret], low_data[ret]};

  always @(posedge clock) begin
    if (reset) begin
      fault <= 0;
      live <= '0;
      done <= '0;
      read_tail <= 0;
      write_tail <= 0;
      ar_head <= 0;
      aw_head <= 0;
      w_head <= 0;
      second <= 0;
      priority_mask <= '1;
      held <= '0;
    end else begin
      if (push) begin
        live[slot] <= 1;
        writing[slot] <= |io_wmask;
        addr_sent[slot] <= 0;
        data_sent[slot] <= 0;
        upper[slot] <= 0;
        failed[slot] <= 0;
        tag[slot] <= io_tag;
        sector[slot] <= io_address[31:4];
        if (|io_wmask) begin
          mask[slot] <= io_wmask;
          payload[slot] <= io_wdata;
          writes[write_tail[PTR-1:0]] <= slot;
          write_tail <= write_tail + 1'b1;
        end else begin
          reads[read_tail[PTR-1:0]] <= slot;
          read_tail <= read_tail + 1'b1;
        end
      end
      if (io_ar_valid && io_ar_ready) begin
        addr_sent[ar] <= 1;
        ar_head <= ar_head + 1'b1;
      end
      if (io_aw_valid && io_aw_ready) begin
        addr_sent[aw] <= 1;
        aw_head <= aw_head + 1'b1;
      end
      if (io_w_valid && io_w_ready) begin
        second <= !second;
        if (second) begin
          data_sent[w] <= 1;
          w_head <= w_head + 1'b1;
        end
      end
      if (io_r_valid) begin
        if (!match_r) fault <= 1;
        else begin
          if (!upper[r]) low_data[r] <= io_r_bits_data;
          else high_data[r] <= io_r_bits_data;
          upper[r] <= 1;
          // Drain malformed long bursts through RLAST before freeing the ID.
          if (io_r_bits_last != upper[r]) fault <= 1;
          if (io_r_bits_resp[1] || io_r_bits_last != upper[r]) failed[r] <= 1;
          if (io_r_bits_last) done[r] <= 1;
        end
      end
      if (io_b_valid) begin
        if (!match_b) fault <= 1;
        else begin
          failed[b] <= io_b_bits_resp[1];
          done[b] <= 1;
        end
      end
      if (io_resp_valid) begin
        if (!io_resp_ready) held <= winner;
        else begin
          held <= '0;
          priority_mask <= ~(winner | (winner - 1'b1));
          live[ret] <= 0;
          done[ret] <= 0;
        end
      end
    end
  end
endmodule
