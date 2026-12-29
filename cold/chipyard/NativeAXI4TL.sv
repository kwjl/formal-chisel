// AXI4 CPU master to 16-byte TileLink A/D. One Get or PutPartial per
// AXI beat. Issue reads and writes independently, with up to DEPTH live
// source tags shared between them. Each issue reserves a response slot
// before sending A, so D need never wait for AXI RREADY or BREADY.
// Separate reorder buffers restore request order on R and B, including
// repeated IDs and interleaved bursts. The platform orders memory effects
// at A acceptance. DEPTH is 2, 4, 8 or 16. ID_BITS is in [1,8].
//
// WT enables the CVA6 extension for exclusive accesses, AXI ATOP and
// one indivisible sector Get per 16-byte cache fill. The plain AXI4
// profile rejects locks. Neither profile consumes cache hints or USER.
// Accept FIXED/INCR/WRAP,
// including narrow strobes. The physical map occupies the low 32 bits.
// Unaligned RAM accesses use an aligned transfer and natural byte lanes.
// Reject unaligned device accesses to avoid preceding read side effects.
module NativeAXI4TL #(
  parameter integer ID_BITS = 4,
  parameter integer WT = 0,
  parameter integer DEPTH = 4
) (
  input wire clock,
  input wire reset,
  input wire io_axi_arvalid,
  output wire io_axi_arready,
  input wire [ID_BITS-1:0] io_axi_arid,
  input wire [63:0] io_axi_araddr,
  input wire [7:0] io_axi_arlen,
  input wire [2:0] io_axi_arsize,
  input wire [1:0] io_axi_arburst,
  input wire io_axi_arlock,
  input wire io_axi_awvalid,
  output wire io_axi_awready,
  input wire [ID_BITS-1:0] io_axi_awid,
  input wire [63:0] io_axi_awaddr,
  input wire [7:0] io_axi_awlen,
  input wire [2:0] io_axi_awsize,
  input wire [1:0] io_axi_awburst,
  input wire io_axi_awlock,
  input wire [5:0] io_axi_awatop,
  output reg [5:0] atomic,
  input wire exclusive_ok,
  input wire io_axi_wvalid,
  output wire io_axi_wready,
  input wire [63:0] io_axi_wdata,
  input wire [7:0] io_axi_wstrb,
  input wire io_axi_wlast,
  output wire io_axi_rvalid,
  input wire io_axi_rready,
  output wire [ID_BITS-1:0] io_axi_rid,
  output wire [63:0] io_axi_rdata,
  output wire [1:0] io_axi_rresp,
  output wire io_axi_rlast,
  output wire io_axi_bvalid,
  input wire io_axi_bready,
  output wire [ID_BITS-1:0] io_axi_bid,
  output wire [1:0] io_axi_bresp,

  input wire auto_buffer_out_a_ready,
  output wire auto_buffer_out_a_valid,
  output reg [2:0] auto_buffer_out_a_bits_opcode,
  output wire [2:0] auto_buffer_out_a_bits_param,
  output reg [3:0] auto_buffer_out_a_bits_size,
  output reg [3:0] auto_buffer_out_a_bits_source,
  output reg [31:0] auto_buffer_out_a_bits_address,
  output reg [15:0] auto_buffer_out_a_bits_mask,
  output reg [127:0] auto_buffer_out_a_bits_data,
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
  localparam integer PTR = $clog2(DEPTH);
  localparam integer CMD = ID_BITS + 64 + 8 + 3 + 2 + 1;
  localparam [1:0] FIXED=0, INCR=1, WRAP=2;
  localparam [1:0] OKAY=0, SLVERR=2, DECERR=3;
  localparam [2:0] PUT_PARTIAL=1, GET=4, ACCESS_ACK=0, ACCESS_DATA=1;

  wire ar_space, aw_space, w_space, ar_valid, aw_valid, w_valid;
  wire [CMD-1:0] ar_head, aw_head;
  wire [5:0] atop;
  wire [63:0] w_data;
  wire [7:0] w_mask;
  wire w_last, pop_ar, pop_aw, pop_w;
  reg [PTR:0] reads, writes;
  assign io_axi_arready = !reset && ar_space && !reads[PTR];
  assign io_axi_awready = !reset && aw_space && !writes[PTR];
  assign io_axi_wready = !reset && w_space;
  wire push_ar = io_axi_arvalid && io_axi_arready;
  wire push_aw = io_axi_awvalid && io_axi_awready;

  NativeAXI4TLQueue #(.WIDTH(CMD), .DEPTH(DEPTH)) ar (
    .clock(clock), .reset(reset), .push(push_ar), .pop(pop_ar),
    .payload({io_axi_arid, io_axi_araddr, io_axi_arlen, io_axi_arsize, io_axi_arburst, io_axi_arlock}),
    .space(ar_space), .valid(ar_valid), .head(ar_head)
  );
  NativeAXI4TLQueue #(.WIDTH(CMD+6), .DEPTH(DEPTH)) aw (
    .clock(clock), .reset(reset), .push(push_aw), .pop(pop_aw),
    .payload({WT != 0 ? io_axi_awatop : 6'd0, io_axi_awid, io_axi_awaddr, io_axi_awlen, io_axi_awsize, io_axi_awburst, io_axi_awlock}),
    .space(aw_space), .valid(aw_valid), .head({atop,aw_head})
  );
  NativeAXI4TLQueue #(.WIDTH(73), .DEPTH(DEPTH)) w (
    .clock(clock), .reset(reset), .push(io_axi_wvalid && io_axi_wready), .pop(pop_w),
    .payload({io_axi_wdata, io_axi_wstrb, io_axi_wlast}),
    .space(w_space), .valid(w_valid), .head({w_data, w_mask, w_last})
  );

  // One response entry per issued beat. Retire write beats internally
  // until the burst's last beat. Only that beat generates a B response.
  reg [PTR:0] r_count, b_count;
  reg [PTR-1:0] r_head, r_tail, b_head, b_tail;
  reg [ID_BITS-1:0] r_id [0:DEPTH-1], b_id [0:DEPTH-1];
  reg [DEPTH-1:0] r_done, b_done, r_last, b_last;
  reg [1:0] r_status [0:DEPTH-1], b_status [0:DEPTH-1];
  reg [1:0] accumulated;
  reg [63:0] r_data [0:DEPTH-1], r_high [0:DEPTH-1];
  reg [DEPTH-1:0] r_pair, r_atomic;
  reg high_beat;
  assign io_axi_rvalid = !reset && |r_count && r_done[r_head];
  assign io_axi_rid = r_id[r_head];
  assign io_axi_rlast = r_last[r_head] && (!r_pair[r_head] || high_beat);
  assign io_axi_rresp = r_status[r_head];
  assign io_axi_rdata = high_beat ? r_high[r_head] : r_data[r_head];
  wire write_complete = !reset && |b_count && b_done[b_head];
  assign io_axi_bvalid = write_complete && b_last[b_head];
  assign io_axi_bid = b_id[b_head];
  assign io_axi_bresp = accumulated | b_status[b_head];
  wire r_fire = io_axi_rvalid && io_axi_rready;
  wire pop_r = r_fire && (!r_pair[r_head] || high_beat);
  wire pop_b = write_complete && (!b_last[b_head] || io_axi_bready);
  wire end_r = pop_r && io_axi_rlast && !r_atomic[r_head];
  wire end_b = io_axi_bvalid && io_axi_bready;

  // Reserve a free TL source while A is stalled. The registered output
  // holds its source, payload and address until the fabric accepts it.
  reg [DEPTH-1:0] reserved, is_write, upper, is_amo, is_exclusive;
  reg [PTR-1:0] read_slot [0:DEPTH-1];
  reg [PTR-1:0] destination [0:DEPTH-1];
  reg [2:0] expected_size [0:DEPTH-1];
  reg [PTR-1:0] source;
  integer s;
  always @* begin
    source = '0;
    for (s=DEPTH-1; s>=0; s=s-1)
      if (!reserved[s]) source = PTR'(s);
  end
  reg a_valid, prefer_write;
  reg [7:0] read_index, write_index;
  assign auto_buffer_out_a_valid = !reset && a_valid;
  assign auto_buffer_out_a_bits_param = 0;
  assign auto_buffer_out_a_bits_corrupt = 0;
  wire a_open = !a_valid || auto_buffer_out_a_ready;
  wire can_read = ar_valid && !r_count[PTR];
  wire returns_old = WT != 0 && atop[5];
  wire can_write = aw_valid && w_valid && !b_count[PTR] && (!returns_old || (!r_count[PTR] && read_index == 0));
  wire writing = can_write && (!can_read || prefer_write);
  wire issue = !reset && a_open && !(&reserved) && (can_read || can_write);
  wire amo = writing && returns_old;
  wire push_r = issue && (!writing || amo);
  wire push_b = issue && writing;

  wire [ID_BITS-1:0] id;
  wire [63:0] start;
  wire [7:0] len;
  wire [2:0] size;
  wire [1:0] burst;
  wire locked;
  assign {id, start, len, size, burst, locked} = writing ? aw_head : ar_head;
  wire [7:0] index = writing ? write_index : read_index;
  wire pair_read = WT != 0 && !writing && !locked && len == 1 && size == 3 &&
                   burst == INCR && start[3:0] == 0 && start[31];
  wire last = index == len || pair_read;
  assign pop_ar = push_r && !writing && last;
  assign pop_aw = push_b && (last || w_last);
  assign pop_w = push_b;

  // Validate the whole burst before its first transfer. In particular,
  // never alias high addresses onto RAM or MMIO in the low four GiB.
  wire [31:0] step = 32'd1 << size;
  wire [31:0] align_mask = step - 1;
  wire [31:0] span = ({24'b0, len} + 1) << size;
  wire [31:0] aligned = start[31:0] & ~align_mask;
  wire [31:0] wrap_mask = span - 1;
  wire [31:0] linear = aligned + ({24'b0, index} << size);
  wire [31:0] address = burst == FIXED ? aligned : burst == WRAP ?
    (aligned & ~wrap_mask) | (linear & wrap_mask) : linear;
  wire unaligned = |(start[31:0] & align_mask);
  wire special = locked || (writing && |atop);
  wire bad_atomic = special && (WT == 0 || len != 0 || unaligned || !start[31] ||
    (size != 2 && size != 3) || (writing && |atop &&
      (locked || !(atop == 6'h30 || atop[5:3] == 3'b100))));
  wire invalid = bad_atomic || |start[63:32] || size > 3 || burst == 3 ||
    (unaligned && !start[31]) || (burst == FIXED && len > 15) ||
    (burst == INCR && ({20'b0, aligned[11:0]} + span > 4096)) ||
    (burst == WRAP && (unaligned || !(len == 1 || len == 3 || len == 7 || len == 15)));

  wire [7:0] lanes = (8'hff >> (8 - step)) << address[2:0];
  wire [7:0] enabled = lanes & ((index == 0 || burst == FIXED) ? (8'hff << start[2:0]) : 8'hff);
  wire malformed = writing && (w_last != last || |(w_mask & ~enabled) || (special && w_mask != enabled));
  wire [7:0] mask = writing ? w_mask : lanes;
  // A zero-strobe write is an acknowledged no-op, never a Get.
  wire local_completion = invalid || malformed || !(|mask);
  wire allocate = issue && !local_completion;
  wire [1:0] local_status = invalid ? DECERR : malformed ? SLVERR : OKAY;

  // Match returning D beats by source, including a same-cycle A/D. A D
  // response can never consume another transaction's reserved result slot.
  wire [PTR-1:0] tag = auto_buffer_out_d_bits_source[PTR-1:0];
  wire [PTR-1:0] result_slot = destination[tag];
  wire [PTR-1:0] rd_slot = read_slot[tag];
  // A combinational manager can condition A.ready on D.ready. Do not
  // depend on A.ready, or inspect the D payload while D.valid is low.
  wire matched = reserved[tag] && (4'(tag) == auto_buffer_out_d_bits_source);
  assign auto_buffer_out_d_ready = !reset && |reserved && (!auto_buffer_out_d_valid || matched);
  wire reply = auto_buffer_out_d_valid && auto_buffer_out_d_ready &&
               (a_open || auto_buffer_out_d_bits_source != auto_buffer_out_a_bits_source);
  // AccessAck[Data] carries no grant, so the sink field is unspecified.
  wire unused_sink = ^auto_buffer_out_d_bits_sink;
  wire failed = auto_buffer_out_d_bits_denied || auto_buffer_out_d_bits_corrupt ||
                auto_buffer_out_d_bits_opcode != (is_write[tag] && !is_amo[tag] ? ACCESS_ACK : ACCESS_DATA) ||
                auto_buffer_out_d_bits_size != {1'b0, expected_size[tag]} ||
                auto_buffer_out_d_bits_param != 0;

  always @(posedge clock) begin
    if (reset) begin
      reads <= 0;
      writes <= 0;
      r_count <= 0;
      high_beat <= 0;
      b_count <= 0;
      r_head <= 0;
      r_tail <= 0;
      b_head <= 0;
      b_tail <= 0;
      reserved <= 0;
      read_index <= 0;
      write_index <= 0;
      prefer_write <= 0;
      a_valid <= 0;
      accumulated <= OKAY;
    end else begin
      if (push_ar != end_r) reads <= push_ar ? reads + 1'b1 : reads - 1'b1;
      if (push_aw != end_b) writes <= push_aw ? writes + 1'b1 : writes - 1'b1;
      if (push_r != pop_r) r_count <= push_r ? r_count + 1'b1 : r_count - 1'b1;
      if (push_b != pop_b) b_count <= push_b ? b_count + 1'b1 : b_count - 1'b1;
      if (a_open) a_valid <= allocate;
      if (issue) prefer_write <= !writing;
      if (push_r) begin
        if (!writing) read_index <= last ? 0 : read_index + 1'b1;
        r_pair[r_tail] <= pair_read;
        r_atomic[r_tail] <= amo;
        r_high[r_tail] <= 0;
        r_id[r_tail] <= id;
        r_last[r_tail] <= last || amo;
        r_done[r_tail] <= local_completion;
        r_status[r_tail] <= local_status;
        r_data[r_tail] <= 0;
        r_tail <= r_tail + 1'b1;
      end
      if (r_fire) high_beat <= !pop_r;
      if (pop_r) r_head <= r_head + 1'b1;
      if (push_b) begin
        write_index <= pop_aw ? 0 : write_index + 1'b1;
        b_id[b_tail] <= id;
        b_last[b_tail] <= pop_aw;
        b_done[b_tail] <= local_completion;
        b_status[b_tail] <= local_status;
        b_tail <= b_tail + 1'b1;
      end
      if (pop_b) begin
        b_head <= b_head + 1'b1;
        accumulated <= b_last[b_head] ? OKAY : accumulated | b_status[b_head];
      end
      if (allocate) begin
        atomic <= locked ? (writing ? 6'd2 : 6'd1) : writing ? atop : 6'd0;
        auto_buffer_out_a_bits_opcode <= writing && !amo ? PUT_PARTIAL : GET;
        auto_buffer_out_a_bits_size <= pair_read ? 4'd4 : {1'b0, size};
        auto_buffer_out_a_bits_source <= 4'(source);
        auto_buffer_out_a_bits_address <= address;
        auto_buffer_out_a_bits_mask <= pair_read ? 16'hffff : address[3] ? {mask, 8'd0} : {8'd0, mask};
        auto_buffer_out_a_bits_data <= writing ? {2{w_data}} : 128'd0;
        reserved[source] <= 1;
        is_write[source] <= writing;
        upper[source] <= address[3];
        destination[source] <= writing ? b_tail : r_tail;
        expected_size[source] <= pair_read ? 3'd4 : size;
        read_slot[source] <= r_tail;
        is_amo[source] <= amo;
        is_exclusive[source] <= locked;
      end
      if (reply) begin
        reserved[tag] <= 0;
        if (is_write[tag]) begin
          b_status[result_slot] <= failed ? SLVERR :
            is_exclusive[tag] && exclusive_ok ? 2'd1 : OKAY;
          b_done[result_slot] <= 1;
        end
        if (!is_write[tag] || is_amo[tag]) begin
          r_status[rd_slot] <= failed ? SLVERR :
            is_exclusive[tag] && exclusive_ok ? 2'd1 : OKAY;
          r_high[rd_slot] <= failed ? 64'b0 : auto_buffer_out_d_bits_data[127:64];
          r_data[rd_slot] <= failed ? 64'b0 :
            upper[tag] ? auto_buffer_out_d_bits_data[127:64] : auto_buffer_out_d_bits_data[63:0];
          r_done[rd_slot] <= 1;
        end
      end
    end
  end
endmodule

// Registered AXI input queue. DEPTH is a power of two in [2,16].
// W beats may arrive before their addresses. There is no WID in AXI4.
module NativeAXI4TLQueue #(
  parameter integer WIDTH = 1,
  parameter integer DEPTH = 4
) (
  input wire clock,
  input wire reset,
  input wire push,
  input wire [WIDTH-1:0] payload,
  input wire pop,
  output wire space,
  output wire valid,
  output wire [WIDTH-1:0] head
);
  localparam integer PTR = $clog2(DEPTH);
  reg [WIDTH-1:0] data [0:DEPTH-1];
  reg [PTR-1:0] rd, wr;
  reg [PTR:0] count;
  assign space = !count[PTR];
  assign valid = |count;
  assign head = data[rd];
  always @(posedge clock) begin
    if (reset) begin
      rd <= 0;
      wr <= 0;
      count <= 0;
    end else begin
      if (push) begin
        data[wr] <= payload;
        wr <= wr + 1'b1;
      end
      if (pop) rd <= rd + 1'b1;
      if (push != pop) count <= push ? count + 1'b1 : count - 1'b1;
    end
  end
endmodule
