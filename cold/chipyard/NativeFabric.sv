// Nonblocking TileLink coherence point. Each entry owns a cache line from
// A acceptance through the final D or GrantAck. The last entry is reserved
// for C traffic, so refills cannot consume all writeback credits. Requests
// for different lines, probes, invalidations and completions run independently.
module NativeFabric #(
  parameter integer N = 1,
  parameter integer DEPTH = 8,
  parameter [N-1:0] WT = '0,
  parameter [3:0] PROBE_SOURCE = 4'd0,
  parameter [4*N-1:0] PROBE_SOURCES = {N{PROBE_SOURCE}}
) (
  input wire clock,
  input wire reset,
  output wire [N-1:0] auto_buffer_out_a_ready,
  input wire [N-1:0] auto_buffer_out_a_valid,
  input wire [N-1:0][2:0] auto_buffer_out_a_bits_opcode,
  input wire [N-1:0][2:0] auto_buffer_out_a_bits_param,
  input wire [N-1:0][3:0] auto_buffer_out_a_bits_size,
  input wire [N-1:0][3:0] auto_buffer_out_a_bits_source,
  input wire [N-1:0][31:0] auto_buffer_out_a_bits_address,
  input wire [N-1:0][15:0] auto_buffer_out_a_bits_mask,
  input wire [N-1:0][127:0] auto_buffer_out_a_bits_data,
  input wire [N-1:0] auto_buffer_out_a_bits_corrupt,
  input wire [N-1:0] auto_buffer_out_b_ready,
  output wire [N-1:0] auto_buffer_out_b_valid,
  output wire [N-1:0][2:0] auto_buffer_out_b_bits_opcode,
  output wire [N-1:0][1:0] auto_buffer_out_b_bits_param,
  output wire [N-1:0][3:0] auto_buffer_out_b_bits_size,
  output wire [N-1:0][3:0] auto_buffer_out_b_bits_source,
  output wire [N-1:0][31:0] auto_buffer_out_b_bits_address,
  output wire [N-1:0][15:0] auto_buffer_out_b_bits_mask,
  output wire [N-1:0][127:0] auto_buffer_out_b_bits_data,
  output wire [N-1:0] auto_buffer_out_b_bits_corrupt,
  output wire [N-1:0] auto_buffer_out_c_ready,
  input wire [N-1:0] auto_buffer_out_c_valid,
  input wire [N-1:0][2:0] auto_buffer_out_c_bits_opcode,
  input wire [N-1:0][2:0] auto_buffer_out_c_bits_param,
  input wire [N-1:0][3:0] auto_buffer_out_c_bits_size,
  input wire [N-1:0][3:0] auto_buffer_out_c_bits_source,
  input wire [N-1:0][31:0] auto_buffer_out_c_bits_address,
  input wire [N-1:0][127:0] auto_buffer_out_c_bits_data,
  input wire [N-1:0] auto_buffer_out_c_bits_corrupt,
  input wire [N-1:0] auto_buffer_out_d_ready,
  output wire [N-1:0] auto_buffer_out_d_valid,
  output wire [N-1:0][2:0] auto_buffer_out_d_bits_opcode,
  output wire [N-1:0][1:0] auto_buffer_out_d_bits_param,
  output wire [N-1:0][3:0] auto_buffer_out_d_bits_size,
  output wire [N-1:0][3:0] auto_buffer_out_d_bits_source,
  output wire [N-1:0][3:0] auto_buffer_out_d_bits_sink,
  output wire [N-1:0] auto_buffer_out_d_bits_denied,
  output wire [N-1:0][127:0] auto_buffer_out_d_bits_data,
  output wire [N-1:0] auto_buffer_out_d_bits_corrupt,
  output wire [N-1:0] auto_buffer_out_e_ready,
  input wire [N-1:0] auto_buffer_out_e_valid,
  input wire [N-1:0][3:0] auto_buffer_out_e_bits_sink,

  // The AXI write-through adapter retains ATOP and exclusive semantics
  // across its internal A/D link. No reserved TileLink encodings are used.
  input wire [N-1:0][5:0] cpu_atomic,
  output wire [N-1:0] cpu_exokay,
  output wire [N-1:0] inv_valid,
  output wire [N-1:0][31:0] inv_address,
  input wire [N-1:0] inv_ready,

  output wire valid,
  input wire ready,
  output wire [3:0] tag,
  output wire [31:0] address,
  output wire [127:0] wdata,
  output wire [15:0] wmask,
  input wire resp_valid,
  input wire [3:0] resp_tag,
  input wire [127:0] resp_data,
  input wire resp_error,
  output reg fabric_fault
);
  localparam integer H = N == 1 ? 1 : $clog2(N);
  localparam integer W = $clog2(DEPTH);
  localparam [3:0] FREE=0, COLLECT=1, SNOOP=2, ISSUE=3, WAIT_MEM=4,
                   COMPLETE=5, DELIVER=6, WAIT_E=7;
  localparam [2:0] PUT=0, PARTIAL=1, GET=4, HINT=5, BLOCK=6, PERM=7;
  localparam [5:0] LR=1, SC=2, SWAP=6'h30;

  function automatic [W-1:0] select_slot(input [DEPTH-1:0] mask);
    integer k;
    begin
      select_slot = '0;
      for (k=DEPTH-1; k>=0; k=k-1)
        if (mask[k]) select_slot = W'(k);
    end
  endfunction
  function automatic [W-1:0] rotate(input [DEPTH-1:0] mask, input [W-1:0] start);
    reg [DEPTH-1:0] upper;
    begin
      upper = mask & ({DEPTH{1'b1}} << start);
      rotate = select_slot((|upper) ? upper : mask);
    end
  endfunction


  wire [3:0] state [0:DEPTH-1];
  wire [H-1:0] hart [0:DEPTH-1];
  wire [31:0] base [0:DEPTH-1];
  wire [25:0] line [0:DEPTH-1];
  wire [3:0] size [0:DEPTH-1], source [0:DEPTH-1];
  wire [2:0] response [0:DEPTH-1];
  wire [5:0] atomic_op [0:DEPTH-1];
  wire [1:0] beat [0:DEPTH-1], last [0:DEPTH-1];
  wire [127:0] payload [0:4*DEPTH-1];
  reg [127:0] result [0:4*DEPTH-1];
  wire [15:0] mask [0:4*DEPTH-1];
  wire [DEPTH-1:0] eviction, write_op, acquire, denied, acked, exclusive;
  wire [N-1:0] probes [0:DEPTH-1], invalidates [0:DEPTH-1];
  wire [N-1:0] reservations;
  wire [31:0] reserved_addr [0:N-1];
  wire [3:0] reserved_size [0:N-1];

  wire [DEPTH-1:0] free_slots, issuable;
  wire [N-1:0] a_eligible, c_eligible;
  wire [DEPTH-1:0] c_collect [0:N-1], a_collect [0:N-1];
  wire [N-1:0] aw, cw;
  wire [H-1:0] src;
  wire is_c, take;
  NativeIngress #(.N(N)) ingress (
    .clock(clock), .reset(reset), .a_eligible(a_eligible), .c_eligible(c_eligible),
    .aw(aw), .cw(cw), .src(src), .is_c(is_c), .take(take),
    .a_ready(auto_buffer_out_a_ready), .c_ready(auto_buffer_out_c_ready)
  );

  wire [2:0] op = is_c ? auto_buffer_out_c_bits_opcode[src] : auto_buffer_out_a_bits_opcode[src];
  wire [3:0] sz = is_c ? auto_buffer_out_c_bits_size[src] : auto_buffer_out_a_bits_size[src];
  wire [31:0] addr = is_c ? auto_buffer_out_c_bits_address[src] : auto_buffer_out_a_bits_address[src];
  wire [127:0] data = is_c ? auto_buffer_out_c_bits_data[src] : auto_buffer_out_a_bits_data[src];
  wire [15:0] enables = is_c ? 16'hffff : auto_buffer_out_a_bits_mask[src];
  wire corrupt = is_c ? auto_buffer_out_c_bits_corrupt[src] : auto_buffer_out_a_bits_corrupt[src];
  wire [5:0] at = !is_c && WT[src] ? cpu_atomic[src] : 0;
  wire grant, store, sc_pass, sc_fail, mutate, new_request;
  wire invalid_atomic = at != 0 && (!addr[31] || (sz != 2 && sz != 3) ||
       (addr[1:0] != 0 || (sz == 3 && addr[2])) ||
       !(at == LR || at == SC || at == SWAP || at[5:3] == 3'b100));
  wire invalid = corrupt || sz > 6 || invalid_atomic ||
                 (!is_c && (op == 2 || op == 3 || (grant && (!addr[31] || sz != 6))));
  wire [DEPTH-1:0] collecting = is_c ? c_collect[src] : a_collect[src];
  wire continuation = |collecting;
  wire [W-1:0] entry = select_slot(continuation ? collecting : free_slots);
  wire [1:0] end_beat = sz == 6 ? 2'd3 : sz == 5 ? 2'd1 : 2'd0;
  wire c_ack = is_c && !op[1] && !continuation;
  wire clean_reply = c_ack && !op[0];
  NativeRequestDecision decision (
    .take(take), .continuation(continuation), .clean_reply(clean_reply),
    .is_c(is_c), .op(op), .at(at), .addr(addr), .sz(sz),
    .reserved(reservations[src]), .reserved_addr(reserved_addr[src]), .reserved_size(reserved_size[src]),
    .out_grant(grant), .out_store(store), .out_pass(sc_pass), .out_fail(sc_fail),
    .out_mutate(mutate), .out_fresh(new_request)
  );

  wire [N-1:0] targets;

  wire [W-1:0] b_slot [0:N-1], i_slot [0:N-1], d_slot [0:N-1];
  wire [N-1:0] b_active, b_sent, i_active, d_active;
  wire [N-1:0] b_fire = auto_buffer_out_b_valid & auto_buffer_out_b_ready;
  wire [N-1:0] i_fire = inv_valid & inv_ready;
  wire [N-1:0] d_fire = auto_buffer_out_d_valid & auto_buffer_out_d_ready;
  wire [N-1:0] e_fire = auto_buffer_out_e_ready & auto_buffer_out_e_valid;
  wire matching_probe = b_active[src] && (b_sent[src] || b_fire[src]) &&
                        addr[31:6] == line[b_slot[src]];
  wire [DEPTH-1:0] stalled_by_c [0:DEPTH-1];

  genvar h, t, u;
  generate
    for (t=0; t<DEPTH; t=t+1) begin : transactions
      assign free_slots[t] = state[t] == FREE;
      assign issuable[t] = state[t] == ISSUE;
      for (u=0; u<DEPTH; u=u+1) begin : dependencies
        NativeDrain dependency (
          .phase(state[u]), .evict(eviction[u]), .base_addr(base[u]),
          .candidate(base[t]), .stall(stalled_by_c[t][u])
        );
      end
    end
    for (h=0; h<N; h=h+1) begin : ports
      wire [DEPTH-1:0] conflict, c_conflict, b_req, i_req, d_req;
      wire [31:0] candidate = auto_buffer_out_a_bits_address[h];
      wire [31:0] release_addr = auto_buffer_out_c_bits_address[h];
      for (t=0; t<DEPTH; t=t+1) begin : check
        NativeConflict hazard (
          .phase(state[t]), .evict(eviction[t]), .base_addr(base[t]),
          .candidate(candidate), .release_addr(release_addr),
          .same_hart(hart[t] == H'(h)), .same_source(source[t] == auto_buffer_out_a_bits_source[h]),
          .incoming_atomic(cpu_atomic[h] != 0), .busy_atomic(atomic_op[t] != 0),
          .a_block(conflict[t]), .c_block(c_conflict[t])
        );
        assign a_collect[h][t] = state[t] == COLLECT && !eviction[t] && hart[t] == H'(h);
        assign c_collect[h][t] = state[t] == COLLECT && eviction[t] && hart[t] == H'(h);
        assign b_req[t] = state[t] == SNOOP && probes[t][h];
        assign i_req[t] = state[t] == SNOOP && invalidates[t][h];
        assign d_req[t] = state[t] == COMPLETE && hart[t] == H'(h);
      end
      NativeEligibility eligibility (
        .a_valid(auto_buffer_out_a_valid[h]), .c_valid(auto_buffer_out_c_valid[h]),
        .a_cont(|a_collect[h]), .c_cont(|c_collect[h]),
        .room(|free_slots[DEPTH-2:0]), .any_free(|free_slots),
        .a_busy(|conflict), .c_busy(|c_conflict), .c_op(auto_buffer_out_c_bits_opcode[h]),
        .allow_a(a_eligible[h]), .allow_c(c_eligible[h])
      );
      wire [W-1:0] b = b_slot[h], d = d_slot[h], inv = i_slot[h];
      assign auto_buffer_out_b_valid[h] = !reset && b_active[h] && !b_sent[h];
      assign auto_buffer_out_b_bits_address[h] = {line[b],6'b0};
      assign inv_valid[h] = !reset && i_active[h];
      assign inv_address[h] = {line[inv],6'b0};
      assign auto_buffer_out_d_valid[h] = !reset && d_active[h];
      NativeDFields d_fields (
        .source(source[d]), .idx(4'(d)), .response(response[d]), .size(size[d]), .acquire(acquire[d]),
        .out_source(auto_buffer_out_d_bits_source[h]), .out_sink(auto_buffer_out_d_bits_sink[h]),
        .out_opcode(auto_buffer_out_d_bits_opcode[h]), .out_size(auto_buffer_out_d_bits_size[h])
      );
      assign auto_buffer_out_d_bits_param[h] = 0;
      assign auto_buffer_out_d_bits_denied[h] = denied[d];
      assign auto_buffer_out_d_bits_corrupt[h] = denied[d] && auto_buffer_out_d_bits_opcode[h][0];
      assign auto_buffer_out_d_bits_data[h] = auto_buffer_out_d_bits_opcode[h][0] && !denied[d] ?
          result[{d,beat[d]}] : 0;
      assign cpu_exokay[h] = d_active[h] && exclusive[d] && !denied[d];
      assign auto_buffer_out_e_ready[h] = !reset;

      // Keep priority encoding combinational and each state register local
      // to one writer so CIRCT can lower the generated ports independently.
      wire [W-1:0] next_b = rotate(b_req,b+1'b1);
      wire [W-1:0] next_i = rotate(i_req,inv+1'b1);
      wire [W-1:0] next_d = rotate(d_req,d+1'b1);
      // Hold each selected channel stable through arbitrary backpressure.
      reg [W-1:0] b_slot_q, i_slot_q, d_slot_q;
      reg b_active_q, b_sent_q, i_active_q, d_active_q;
      assign b_slot[h] = b_slot_q;
      assign i_slot[h] = i_slot_q;
      assign d_slot[h] = d_slot_q;
      assign b_active[h] = b_active_q;
      assign b_sent[h] = b_sent_q;
      assign i_active[h] = i_active_q;
      assign d_active[h] = d_active_q;
      always @(posedge clock) begin
        if (reset) begin
          b_active_q <= 0;
          b_sent_q <= 0;
          i_active_q <= 0;
          d_active_q <= 0;
          b_slot_q <= 0;
          i_slot_q <= 0;
          d_slot_q <= 0;
        end else begin
          if (!b_active_q && |b_req) begin
            b_slot_q <= next_b;
            b_active_q <= 1;
            b_sent_q <= 0;
          end
          if (b_fire[h]) b_sent_q <= 1;
          if (take && c_ack && matching_probe && cw[h]) b_active_q <= 0;
          if (!i_active_q && |i_req) begin
            i_slot_q <= next_i;
            i_active_q <= 1;
          end
          if (i_fire[h]) i_active_q <= 0;
          if (!d_active_q && |d_req) begin
            d_slot_q <= next_d;
            d_active_q <= 1;
          end
          if (d_fire[h] && beat[d] == last[d]) d_active_q <= 0;
        end
      end
    end
  endgenerate

  assign auto_buffer_out_b_bits_opcode = {N{3'd6}};
  assign auto_buffer_out_b_bits_param = {N{2'd2}};
  assign auto_buffer_out_b_bits_size = {N{4'd6}};
  assign auto_buffer_out_b_bits_source = PROBE_SOURCES;
  assign auto_buffer_out_b_bits_mask = '1;
  assign auto_buffer_out_b_bits_data = '0;
  assign auto_buffer_out_b_bits_corrupt = '0;

  reg mem_busy;
  reg [W-1:0] chosen, cursor;
  wire [W-1:0] m = mem_busy ? chosen : rotate(issuable,cursor);
  wire [W-1:0] r = resp_tag[W-1:0];
  assign valid = !reset && (mem_busy || |issuable);
  assign tag = 4'(m);
  assign address = base[m] + {26'd0,beat[m],4'b0};
  assign wdata = payload[{m,beat[m]}];
  assign wmask = write_op[m] ? mask[{m,beat[m]}] : 0;

  // One atomic ALU on the returning sector port, shared across slots.
  wire [127:0] modified;
  NativeAtomicALU rmw (
    .resp_data(resp_data), .operand(payload[{r,2'b0}]), .base_q(base[r]),
    .size_q(size[r]), .atomic_op_q(atomic_op[r]), .modified(modified)
  );
  // The same clock that installs a grant snapshots the previous owner
  // into probes. The line lock excludes a second lookup until retirement.
  NativeDirectory #(.N(N)) dest (
    .clock(clock), .reset(reset), .addr(addr), .aw(aw), .src(src),
    .new_request(new_request), .grant(grant), .invalid(invalid), .targets(targets)
  );
  wire matching_response = 4'(r) == resp_tag && state[r] == WAIT_MEM;
  wire [N-1:0] bad_ack;
  always @(posedge clock) begin
    if (reset) begin
      fabric_fault <= 0;
      mem_busy <= 0;
      cursor <= 0;
    end else begin
      if (valid) begin
        chosen <= m;
        mem_busy <= !ready;
        if (ready) cursor <= m + 1'b1;
      end
      if (take) begin
        if (c_ack && !matching_probe) fabric_fault <= 1;
        if (is_c && (corrupt || !op[2])) fabric_fault <= 1;
      end
      if (resp_valid && (!matching_response || (resp_error && eviction[r]))) fabric_fault <= 1;
      if (resp_valid && matching_response && !write_op[r])
        result[{r,beat[r]}] <= resp_data;
      if (|bad_ack) fabric_fault <= 1;
    end
  end

  generate
    for (h=0; h<N; h=h+1) begin : monitors
      wire [W-1:0] s = W'(auto_buffer_out_e_bits_sink[h]);
      assign bad_ack[h] = e_fire[h] && !(auto_buffer_out_e_bits_sink[h] == 4'(s) && acquire[s] &&
                  hart[s] == H'(h) && !acked[s] && (state[s] == WAIT_E ||
                  (d_active[h] && d_slot[h] == s)));
      NativeReservation monitor (
        .clock(clock), .reset(reset), .new_request(new_request), .own(aw[h]),
        .is_c(is_c), .op(op), .at(at), .addr(addr), .mutate(mutate),
        .resp_valid(resp_valid), .matching_response(matching_response),
        .resp_error(resp_error), .resp_op(atomic_op[r]), .resp_own(hart[r] == H'(h)),
        .resp_addr(base[r]), .resp_size(size[r]),
        .reservations_q(reservations[h]), .reserved_addr_q(reserved_addr[h]),
        .reserved_size_q(reserved_size[h])
      );
    end

    // Each slot has one state writer. Different slots can accept D and E
    // on the same clock as a RAM response and a new A or C request.
    for (t=0; t<DEPTH; t=t+1) begin : contexts
      wire [H-1:0] port = hart[t];
      wire delivering = state[t] == COMPLETE || state[t] == DELIVER;
      wire selected = delivering && d_active[port] && d_slot[port] == W'(t);
      wire ack = (delivering || state[t] == WAIT_E) && e_fire[port] && !bad_ack[port] && auto_buffer_out_e_bits_sink[port] == 4'(t);
      wire [N-1:0] snooped;
      for (h=0; h<N; h=h+1) begin : completed
        assign snooped[h] = i_fire[h] && i_slot[h] == W'(t);
      end
      reg [3:0] state_q, size_q;
      reg [H-1:0] hart_q;
      reg [31:0] base_q;
      reg [2:0] response_q;
      reg [5:0] atomic_op_q;
      reg [1:0] beat_q, last_q;
      reg [127:0] payload_q [0:3];
      reg [15:0] mask_q [0:3];
      reg eviction_q, voluntary_q, write_op_q, acquire_q, denied_q, acked_q, exclusive_q;
      reg [N-1:0] probes_q, invalidates_q;
      assign line[t] = base_q[31:6];
      assign state[t] = state_q;
      assign size[t] = size_q;
      NativeSlotTag source_tag (
        .clock(clock), .reset(reset), .take(take), .clean_reply(clean_reply),
        .chosen_entry(entry == W'(t)), .continuation(continuation), .is_c(is_c),
        .a_src(auto_buffer_out_a_bits_source[src]), .c_src(auto_buffer_out_c_bits_source[src]),
        .source(source[t])
      );
      assign hart[t] = hart_q;
      assign base[t] = base_q;
      assign response[t] = response_q;
      assign atomic_op[t] = atomic_op_q;
      assign beat[t] = beat_q;
      assign last[t] = last_q;
      for (u=0; u<4; u=u+1) begin : sectors
        assign payload[4*t+u] = payload_q[u];
        assign mask[4*t+u] = mask_q[u];
      end
      assign eviction[t] = eviction_q;
      assign write_op[t] = write_op_q;
      assign acquire[t] = acquire_q;
      assign denied[t] = denied_q;
      assign acked[t] = acked_q;
      assign exclusive[t] = exclusive_q;
      assign probes[t] = probes_q;
      assign invalidates[t] = invalidates_q;
      always @(posedge clock) begin
        if (reset) state_q <= FREE;
        else begin
          if (state_q == SNOOP) begin
            invalidates_q <= invalidates_q & ~snooped;
            if (take && c_ack && matching_probe && b_slot[src] == W'(t))
              probes_q <= probes_q & ~cw;
            if (!(|probes_q) && !(|invalidates_q) && !(|stalled_by_c[t]) &&
                !(take && is_c && addr[31:6] == base_q[31:6])) begin
              state_q <= denied_q || response_q == 2 || response_q == 4 ||
                          (atomic_op_q == SC && !exclusive_q) ? COMPLETE : ISSUE;
            end
          end
          if (valid && ready && m == W'(t)) state_q <= WAIT_MEM;
          if (take && !clean_reply && entry == W'(t)) begin
            if (continuation) begin
              payload_q[beat_q] <= data;
              mask_q[beat_q] <= enables;
              if (corrupt && !is_c) denied_q <= 1;
              if (beat_q == last_q) begin
                state_q <= is_c ? ISSUE : SNOOP;
                beat_q <= 0;
              end else beat_q <= beat_q + 1'b1;
            end else begin
              hart_q <= src;
              base_q <= addr;
              size_q <= sz;
              payload_q[0] <= data;
              mask_q[0] <= enables;
              eviction_q <= is_c;
              voluntary_q <= is_c && op[1];
              write_op_q <= is_c || store;
              acquire_q <= grant;
              acked_q <= 0;
              denied_q <= !is_c && invalid;
              atomic_op_q <= at;
              exclusive_q <= at == LR || (at == SC && sc_pass);
              response_q <= is_c ? 3'd6 : op == BLOCK ? 3'd5 : op == PERM ? 3'd4 :
                                 op == HINT ? 3'd2 : store ? 3'd0 : 3'd1;
              probes_q <= !is_c && addr[31] && op != HINT && !invalid && !sc_fail
                               ? targets & ~(grant ? aw : '0) : '0;
              invalidates_q <= mutate && addr[31] && !invalid ? WT : '0;
              beat_q <= 0;
              last_q <= (op == PERM && !is_c) || (is_c && !op[0]) || (!is_c && op == HINT)
                             ? 0 : end_beat;
              if (is_c && !op[0]) state_q <= COMPLETE;
              else if (end_beat != 0 && (is_c || store)) begin
                beat_q <= 1;
                state_q <= COLLECT;
              end else state_q <= is_c ? ISSUE : SNOOP;
            end
          end
          if (resp_valid && matching_response && r == W'(t)) begin
            if (resp_error && !eviction_q) denied_q <= 1;
            if (atomic_op_q[5] && !write_op_q && !resp_error) begin
              // Keep the line locked across both phases of a read-modify-write.
              payload_q[0] <= modified;
              write_op_q <= 1;
              state_q <= ISSUE;
            end else if (beat_q != last_q) begin
              beat_q <= beat_q + 1'b1;
              state_q <= ISSUE;
            end else begin
              beat_q <= 0;
              if (write_op_q) last_q <= 0;
              if (eviction_q && !voluntary_q) state_q <= FREE;
              else state_q <= COMPLETE;
            end
          end
          if (ack) begin
            acked_q <= 1;
            if (state_q == WAIT_E) state_q <= FREE;
          end
          if (selected) begin
            if (state_q == COMPLETE) state_q <= DELIVER;
            if (d_fire[port]) begin
              if (beat_q != last_q) beat_q <= beat_q + 1'b1;
              else state_q <= acquire_q && !acked_q && !ack ? WAIT_E : FREE;
            end
          end
        end
      end
    end
  endgenerate

endmodule

// Standalone proof boundaries shared by the manager and CIRCT verification.
module NativeSlotTag (
  input wire clock, reset, take, clean_reply, chosen_entry, continuation, is_c,
  input wire [3:0] a_src, c_src,
  output wire [3:0] source
);
  // A free slot's source is unspecified until the first accepted beat.
  reg [3:0] source_q;
  always @(posedge clock) begin
    if (!reset && take && !clean_reply && chosen_entry && !continuation)
      source_q <= is_c ? c_src : a_src;
  end
  assign source = source_q;
endmodule

module NativeDFields (
  input wire [3:0] source, idx,
  input wire [2:0] response,
  input wire [3:0] size,
  input wire acquire,
  output wire [3:0] out_source, out_sink,
  output wire [2:0] out_opcode,
  output wire [3:0] out_size
);
  assign out_source = source;
  assign out_sink = acquire ? idx : 4'd0;
  assign out_opcode = response;
  assign out_size = size;
endmodule

module NativeWinners #(
  parameter integer N = 1,
  localparam integer H = N == 1 ? 1 : $clog2(N)
) (
  input wire [N-1:0] a_pool, c_pool,
  input wire reset, favor_a,
  output wire [N-1:0] aw, cw,
  output wire [H-1:0] src,
  output wire is_c, take
);
  function automatic [H-1:0] select_hart(input [N-1:0] mask);
    integer k;
    begin
      select_hart = '0;
      for (k=0; k<N; k=k+1)
        if (mask[k]) select_hart = H'(k);
    end
  endfunction
  assign cw = favor_a && (|a_pool) ? '0 : c_pool & -c_pool;
  assign aw = (|cw) ? '0 : a_pool & -a_pool;
  assign src = select_hart(aw | cw);
  assign is_c = |cw;
  assign take = !reset && |(aw | cw);
endmodule

module NativeIngress #(
  parameter integer N = 1,
  localparam integer H = N == 1 ? 1 : $clog2(N)
) (
  input wire clock, reset,
  input wire [N-1:0] a_eligible, c_eligible,
  output wire [N-1:0] aw, cw, a_ready, c_ready,
  output wire [H-1:0] src,
  output wire is_c, take
);
  reg [N-1:0] a_priority, c_priority;
  wire [N-1:0] a_pref = a_eligible & a_priority;
  wire [N-1:0] c_pref = c_eligible & c_priority;
  wire [N-1:0] a_pool = |a_pref ? a_pref : a_eligible;
  wire [N-1:0] c_pool = |c_pref ? c_pref : c_eligible;
  // Alternate traffic classes when both are eligible. A still cannot
  // consume the final C credit. Reset gives a pending writeback first turn.
  reg favor_a;
  NativeWinners #(.N(N)) choose (
    .reset(reset), .favor_a(favor_a), .a_pool(a_pool), .c_pool(c_pool),
    .aw(aw), .cw(cw), .src(src), .is_c(is_c), .take(take)
  );
  assign a_ready = reset ? '0 : aw;
  assign c_ready = reset ? '0 : cw;

  always @(posedge clock) begin
    if (reset) begin
      favor_a <= 0;
      a_priority <= '1;
      c_priority <= '1;
    end else if (take) begin
      favor_a <= is_c;
      if (is_c) c_priority <= ~(cw | (cw - 1'b1));
      else a_priority <= ~(aw | (aw - 1'b1));
    end
  end
endmodule

// A hit identifies the sole possible dirty owner. On a collision, probe
// every hart that has ever requested permission.
module NativeDirectory #(
  parameter integer N = 1,
  localparam integer H = N == 1 ? 1 : $clog2(N)
)(
  input wire clock, reset,
  input wire [31:0] addr,
  input wire [N-1:0] aw,
  input wire [H-1:0] src,
  input wire new_request, grant, invalid,
  output wire [N-1:0] targets
);
  reg [N-1:0] allocated;
  reg [63:0] known;
  reg [19:0] directory [63:0];
  reg [H-1:0] owner [63:0];
  wire [5:0] idx = addr[11:6];
  wire hit = known[idx] && directory[idx] == addr[31:12];
  assign targets = hit ? (N'(1) << owner[idx]) : allocated;
  always @(posedge clock) begin
    if (reset) begin
      known <= 0;
      allocated <= 0;
    end else if (new_request && grant && !invalid) begin
      known[idx] <= 1;
      directory[idx] <= addr[31:12];
      owner[idx] <= src;
      allocated <= allocated | aw;
    end
  end
endmodule

module NativeAtomicALU (
  input wire [127:0] resp_data, operand,
  input wire [31:0] base_q,
  input wire [3:0] size_q,
  input wire [5:0] atomic_op_q,
  output wire [127:0] modified
);
  // The operand for ATOP_CLR is inverted by CVA6 for AMOAND. Pick the
  // natural word first, then sign-extend only the signed comparisons.
  function automatic [127:0] modify(input [127:0] old, input [127:0] operand,
                                   input [5:0] op, input word32, input sign_extend, input [1:0] lane);
    reg [63:0] x, y, z;
    reg [6:0] shift;
    begin
      shift = {lane,5'b0};
      x = 64'(old >> shift);
      y = 64'(operand >> shift);
      if (word32) begin
        x[63:32] = {32{x[31] && sign_extend}};
        y[63:32] = {32{y[31] && sign_extend}};
      end
      case (op)
        6'h20: z = x + y;
        6'h21: z = x & ~y;
        6'h22: z = x ^ y;
        6'h23: z = x | y;
        6'h24: z = $signed(x) > $signed(y) ? x : y;
        6'h25: z = $signed(x) < $signed(y) ? x : y;
        6'h26: z = x > y ? x : y;
        6'h27: z = x < y ? x : y;
        default: z = y;
      endcase
      modify = {64'd0,z} << shift;
    end
  endfunction
  wire [1:0] lane_select = base_q[3:2];
  wire signed_word = size_q == 2 && !atomic_op_q[1];
  assign modified = modify(resp_data, operand, atomic_op_q, size_q == 2, signed_word, lane_select);
endmodule

module NativeRequestDecision (
  input wire take, continuation, clean_reply, is_c,
  input wire [2:0] op, input wire [5:0] at,
  input wire [31:0] addr, input wire [3:0] sz,
  input wire reserved, input wire [31:0] reserved_addr, input wire [3:0] reserved_size,
  output wire out_grant, out_store, out_pass, out_fail, out_mutate, out_fresh
);
  localparam [2:0] PUT=0, PARTIAL=1, BLOCK=6, PERM=7;
  localparam [5:0] SC=2;
  wire grant = !is_c && (op == BLOCK || op == PERM);
  wire store = !is_c && (op == PUT || op == PARTIAL);
  wire sc_pass = reserved && reserved_addr == addr && reserved_size == sz;
  wire sc_fail = at == SC && !sc_pass;
  wire mutate = !is_c && !sc_fail && (store || grant || at[5]);
  wire new_request = take && !continuation && !clean_reply;
  assign out_grant = grant;
  assign out_store = store;
  assign out_pass = sc_pass;
  assign out_fail = sc_fail;
  assign out_mutate = mutate;
  assign out_fresh = new_request;
endmodule

module NativeReservation (
  input wire clock, reset, new_request, own, is_c,
  input wire [2:0] op, input wire [5:0] at, input wire [31:0] addr,
  input wire mutate, resp_valid, matching_response, resp_error,
  input wire [5:0] resp_op, input wire resp_own,
  input wire [31:0] resp_addr, input wire [3:0] resp_size,
  output reg reservations_q, output reg [31:0] reserved_addr_q,
  output reg [3:0] reserved_size_q
);
  localparam [5:0] LR=1, SC=2;
  always @(posedge clock) begin
    if (reset) reservations_q <= 0;
    else begin
      if (new_request && ((own && (at == SC || at == LR)) ||
          ((mutate || (is_c && op[0])) && reserved_addr_q[31:6] == addr[31:6])))
        reservations_q <= 0;
      if (resp_valid && matching_response && !resp_error && resp_op == LR && resp_own) begin
        reservations_q <= 1;
        reserved_addr_q <= resp_addr;
        reserved_size_q <= resp_size;
      end
    end
  end
endmodule

module NativeDrain (
  input wire [3:0] phase, input wire evict,
  input wire [31:0] base_addr, candidate,
  output wire stall
);
  assign stall = phase != 0 && evict && candidate[31:6] == base_addr[31:6];
endmodule

module NativeConflict (
  input wire [3:0] phase, input wire evict,
  input wire [31:0] base_addr, candidate, release_addr,
  input wire same_hart, same_source, incoming_atomic, busy_atomic,
  output wire a_block, c_block
);
  localparam [3:0] FREE=0, COLLECT=1, SNOOP=2;
  assign a_block = phase != FREE &&
    (candidate[31:6] == base_addr[31:6] ||
     (!candidate[31] && !base_addr[31] && candidate[31:16] != 1 && base_addr[31:16] != 1) ||
     (!evict && same_hart && (same_source || (incoming_atomic && busy_atomic))));
  // Drain a racing release before the snoop completes. Once the line is
  // past SNOOP, a release may no longer interpose in a read/modify/write.
  assign c_block = phase != FREE && release_addr[31:6] == base_addr[31:6] &&
    (evict || (phase != SNOOP && phase != COLLECT));
endmodule

module NativeEligibility (
  input wire a_valid, c_valid, a_cont, c_cont, room, any_free, a_busy, c_busy,
  input wire [2:0] c_op, output wire allow_a, allow_c
);
  assign allow_a = a_valid && (a_cont || (room && !a_busy));
  assign allow_c = c_valid && (c_cont || (any_free && !c_busy) || c_op == 4);
endmodule
