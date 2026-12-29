// Frozen reference for NativeSystem.BridgeRTL, translated separately
// from the linked NativeAXI4TL.sv. Only revise after reviewing changes to
// the reference transition. Never refresh this file during a build.
// This equivalence check detects regressions. A bug shared by both designs
// requires an independent property, such as the arbitration or atomic proofs.
//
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
  output wire [3:0] auto_buffer_out_a_bits_source,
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
  localparam [1:0] OKAY = 0;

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
  reg [DEPTH-1:0] is_write, upper, is_amo, is_exclusive;
  reg [PTR-1:0] read_slot [0:DEPTH-1];
  reg [PTR-1:0] destination [0:DEPTH-1];
  reg [2:0] expected_size [0:DEPTH-1];
  wire [PTR-1:0] source;
  wire writing, a_open, allocate, push_r, push_b, amo, pair_read, last;
  wire local_completion, reply, available;
  wire [1:0] local_status;
  wire [7:0] read_index, write_index;
  wire [31:0] address;
  wire [5:0] operation;
  wire [2:0] opcode;
  wire [3:0] transfer_size;
  wire [15:0] strobe;
  wire [127:0] data;
  assign auto_buffer_out_a_bits_param = 0;
  assign auto_buffer_out_a_bits_corrupt = 0;

  wire [ID_BITS-1:0] id;
  wire [63:0] start;
  wire [7:0] len;
  wire [2:0] size;
  wire [1:0] burst;
  wire locked;
  assign {id, start, len, size, burst, locked} = writing ? aw_head : ar_head;
  wire [7:0] index = writing ? write_index : read_index;
  NativeAXIIssue scheduler (
    .clock(clock), .reset(reset), .ar_valid(ar_valid), .aw_valid(aw_valid), .w_valid(w_valid),
    .r_full(r_count[PTR]), .b_full(b_count[PTR]), .source_full(!available),
    .wt_mode(WT != 0), .auto_buffer_out_a_ready(auto_buffer_out_a_ready),
    .read_index(read_index), .index(index), .atop(atop), .locked(locked), .start(start),
    .w_data(w_data), .size(size), .burst(burst), .w_mask(w_mask), .len(len), .w_last(w_last),
    .auto_buffer_out_a_valid(auto_buffer_out_a_valid), .out_writing(writing), .a_open(a_open),
    .amo(amo), .pair_read(pair_read), .out_local_completion(local_completion), .local_status(local_status),
    .command({allocate, push_r, push_b, operation, opcode, transfer_size, address, strobe, data})
  );
  NativeAXIBurst beats (
    .clock(clock), .reset(reset), .writing(writing), .push_r(push_r), .push_b(push_b),
    .pair_read(pair_read), .w_last(w_last), .ar_len(ar_head[13:6]), .aw_len(aw_head[13:6]),
    .read_index(read_index), .write_index(write_index),
    .pop_ar(pop_ar), .pop_aw(pop_aw), .pop_w(pop_w), .last(last)
  );
  NativeAXISource #(.DEPTH(DEPTH)) sources (
    .clock(clock), .reset(reset), .allocate(allocate), .a_open(a_open),
    .auto_buffer_out_d_valid(auto_buffer_out_d_valid),
    .auto_buffer_out_d_bits_source(auto_buffer_out_d_bits_source),
    .source(source), .auto_buffer_out_a_bits_source(auto_buffer_out_a_bits_source),
    .reply(reply), .available(available), .auto_buffer_out_d_ready(auto_buffer_out_d_ready)
  );

  // Match returning D beats by source, including a same-cycle A/D. A D
  // response can never consume another transaction's reserved result slot.
  wire [PTR-1:0] tag = auto_buffer_out_d_bits_source[PTR-1:0];
  wire [PTR-1:0] result_slot = destination[tag];
  wire [PTR-1:0] rd_slot = read_slot[tag];
  wire unused_sink = ^auto_buffer_out_d_bits_sink;
  wire [1:0] b_code, r_code;
  wire [63:0] r_value, high_data;
  NativeAXIReply decoder (
    .is_write(is_write[tag]), .is_amo(is_amo[tag]), .is_exclusive(is_exclusive[tag]),
    .exclusive_ok(exclusive_ok), .upper(upper[tag]), .expected_size(expected_size[tag]),
    .auto_buffer_out_d_bits_denied(auto_buffer_out_d_bits_denied),
    .auto_buffer_out_d_bits_corrupt(auto_buffer_out_d_bits_corrupt),
    .auto_buffer_out_d_bits_opcode(auto_buffer_out_d_bits_opcode),
    .auto_buffer_out_d_bits_size(auto_buffer_out_d_bits_size),
    .auto_buffer_out_d_bits_param(auto_buffer_out_d_bits_param),
    .auto_buffer_out_d_bits_data(auto_buffer_out_d_bits_data),
    .packet({b_code, r_code, r_value}), .high_data(high_data)
  );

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
      accumulated <= OKAY;
    end else begin
      if (push_ar != end_r) reads <= push_ar ? reads + 1'b1 : reads - 1'b1;
      if (push_aw != end_b) writes <= push_aw ? writes + 1'b1 : writes - 1'b1;
      if (push_r != pop_r) r_count <= push_r ? r_count + 1'b1 : r_count - 1'b1;
      if (push_b != pop_b) b_count <= push_b ? b_count + 1'b1 : b_count - 1'b1;
      if (push_r) begin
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
        atomic <= operation;
        auto_buffer_out_a_bits_opcode <= opcode;
        auto_buffer_out_a_bits_size <= transfer_size;
        auto_buffer_out_a_bits_address <= address;
        auto_buffer_out_a_bits_mask <= strobe;
        auto_buffer_out_a_bits_data <= data;
        is_write[source] <= writing;
        upper[source] <= address[3];
        destination[source] <= writing ? b_tail : r_tail;
        expected_size[source] <= pair_read ? 3'd4 : size;
        read_slot[source] <= r_tail;
        is_amo[source] <= amo;
        is_exclusive[source] <= locked;
      end
      if (reply) begin
        if (is_write[tag]) begin
          b_status[result_slot] <= b_code;
          b_done[result_slot] <= 1;
        end
        if (!is_write[tag] || is_amo[tag]) begin
          r_status[rd_slot] <= r_code;
          r_high[rd_slot] <= high_data;
          r_data[rd_slot] <= r_value;
          r_done[rd_slot] <= 1;
        end
      end
    end
  end
endmodule


// A and D share source tags. The priority encoder reads the old mask,
// and a concurrent D can only retire a previously live source.
module NativeAXISource #(
  parameter integer DEPTH = 4,
  localparam integer PTR = $clog2(DEPTH)
) (
  input wire clock, reset, allocate, a_open, auto_buffer_out_d_valid,
  input wire [3:0] auto_buffer_out_d_bits_source,
  output reg [PTR-1:0] source,
  output reg [3:0] auto_buffer_out_a_bits_source,
  output wire reply, available, auto_buffer_out_d_ready
);
  reg [DEPTH-1:0] reserved;
  integer s;
  always @* begin
    source = '0;
    for (s=DEPTH-1; s>=0; s=s-1)
      if (!reserved[s]) source = PTR'(s);
  end
  wire [PTR-1:0] tag = auto_buffer_out_d_bits_source[PTR-1:0];
  assign available = !(&reserved);
  // A combinational manager can condition A.ready on D.ready. Do not
  // depend on A.ready, or inspect the D payload while D.valid is low.
  wire matched = reserved[tag] && (4'(tag) == auto_buffer_out_d_bits_source);
  assign auto_buffer_out_d_ready = !reset && |reserved && (!auto_buffer_out_d_valid || matched);
  assign reply = auto_buffer_out_d_valid && auto_buffer_out_d_ready &&
               (a_open || auto_buffer_out_d_bits_source != auto_buffer_out_a_bits_source);
  always @(posedge clock) begin
    if (reset) reserved <= 0;
    else begin
      if (allocate) begin
        auto_buffer_out_a_bits_source <= 4'(source);
        reserved[source] <= 1;
      end
      if (reply) reserved[tag] <= 0;
    end
  end
endmodule

module NativeAXIBurst (
  input wire clock, reset, writing, push_r, push_b, pair_read, w_last,
  input wire [7:0] ar_len, aw_len,
  output reg [7:0] read_index, write_index,
  output wire pop_ar, pop_aw, pop_w, last
);
  wire [7:0] index = writing ? write_index : read_index;
  wire [7:0] len = writing ? aw_len : ar_len;
  assign last = index == len || pair_read;
  assign pop_ar = push_r && !writing && last;
  assign pop_aw = push_b && (last || w_last);
  assign pop_w = push_b;
  always @(posedge clock) begin
    if (reset) begin
      read_index <= 0;
      write_index <= 0;
    end else begin
      if (push_r && !writing) read_index <= last ? 0 : read_index + 1'b1;
      if (push_b) write_index <= pop_aw ? 0 : write_index + 1'b1;
    end
  end
endmodule

// AXI arbitration and beat validation. The same issue decision reserves
// the response queue positions and feeds the registered TileLink output.
module NativeAXIIssue (
  input wire clock, reset, ar_valid, aw_valid, w_valid, r_full, b_full,
  input wire source_full, wt_mode, auto_buffer_out_a_ready,
  input wire [7:0] read_index, index,
  input wire [5:0] atop,
  input wire locked,
  input wire [63:0] start, w_data,
  input wire [2:0] size,
  input wire [1:0] burst,
  input wire [7:0] w_mask, len,
  input wire w_last,
  output wire auto_buffer_out_a_valid, out_writing, a_open, amo, pair_read,
  output wire out_local_completion,
  output wire [1:0] local_status,
  output wire [191:0] command
);
  localparam [1:0] FIXED=0, INCR=1, WRAP=2;
  localparam [1:0] OKAY=0, SLVERR=2, DECERR=3;
  localparam [2:0] PUT_PARTIAL=1, GET=4;

  reg a_valid, prefer_write;
  wire issue, allocate, push_r, push_b, selected_read, selected_write;
  wire writing, local_completion;
  assign out_writing = writing;
  assign out_local_completion = local_completion;
  assign selected_read = issue && !writing;
  assign selected_write = issue && writing;
  assign auto_buffer_out_a_valid = !reset && a_valid;
  assign a_open = !a_valid || auto_buffer_out_a_ready;
  wire can_read = ar_valid && !r_full;
  wire returns_old = wt_mode && atop[5];
  wire can_write = aw_valid && w_valid && !b_full && (!returns_old || (!r_full && read_index == 0));
  assign writing = can_write && (!can_read || prefer_write);
  assign issue = !reset && a_open && !source_full && (can_read || can_write);
  assign amo = writing && returns_old;
  assign push_r = selected_read || (issue && amo);
  assign push_b = selected_write;

  assign pair_read = wt_mode && !writing && !locked && len == 1 && size == 3 &&
                   burst == INCR && start[3:0] == 0 && start[31];
  wire last = index == len || pair_read;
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
  wire bad_atomic = special && (!wt_mode || len != 0 || unaligned || !start[31] ||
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
  assign local_completion = invalid || malformed || !(|mask);
  assign allocate = issue && !local_completion;
  assign local_status = invalid ? DECERR : malformed ? SLVERR : OKAY;

  wire [5:0] operation = locked ? (writing ? 6'd2 : 6'd1) : writing ? atop : 6'd0;
  wire [2:0] opcode = writing && !amo ? PUT_PARTIAL : GET;
  wire [3:0] transfer_size = pair_read ? 4'd4 : {1'b0, size};
  wire [15:0] strobe = pair_read ? 16'hffff : address[3] ? {mask, 8'd0} : {8'd0, mask};
  wire [127:0] data = writing ? {2{w_data}} : 128'd0;
  assign command = {allocate, push_r, push_b, operation, opcode, transfer_size, address, strobe, data};
  always @(posedge clock) begin
    if (reset) begin
      prefer_write <= 0;
      a_valid <= 0;
    end else begin
      if (a_open) a_valid <= allocate;
      if (issue) prefer_write <= !writing;
    end
  end
endmodule

module NativeAXIReply (
  input wire is_write, is_amo, is_exclusive, exclusive_ok, upper,
  input wire [2:0] expected_size,
  input wire auto_buffer_out_d_bits_denied, auto_buffer_out_d_bits_corrupt,
  input wire [2:0] auto_buffer_out_d_bits_opcode,
  input wire [3:0] auto_buffer_out_d_bits_size,
  input wire [1:0] auto_buffer_out_d_bits_param,
  input wire [127:0] auto_buffer_out_d_bits_data,
  output wire [67:0] packet,
  output wire [63:0] high_data
);
  localparam [1:0] OKAY=0, SLVERR=2;
  localparam [2:0] ACCESS_ACK=0, ACCESS_DATA=1;
  wire failed = auto_buffer_out_d_bits_denied || auto_buffer_out_d_bits_corrupt ||
                auto_buffer_out_d_bits_opcode != (is_write && !is_amo ? ACCESS_ACK : ACCESS_DATA) ||
                auto_buffer_out_d_bits_size != {1'b0, expected_size} ||
                auto_buffer_out_d_bits_param != 0;

  wire [1:0] status = failed ? SLVERR : is_exclusive && exclusive_ok ? 2'd1 : OKAY;
  wire [63:0] data = failed ? 64'b0 :
    upper ? auto_buffer_out_d_bits_data[127:64] : auto_buffer_out_d_bits_data[63:0];
  assign packet = {status, status, data};
  assign high_data = failed ? 64'b0 : auto_buffer_out_d_bits_data[127:64];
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
