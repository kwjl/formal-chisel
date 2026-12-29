// Frozen connection specification for NativeFabric at 026eebb.
// Only the parent is frozen. Its children are checked separately.
// Deliberately review wiring changes independently of the generator.
// Nonblocking TileLink coherence point. Each entry owns a cache line from
// A acceptance through the final D or GrantAck. The last entry is reserved
// for C traffic, so refills cannot consume all writeback credits. Requests
// for different lines, probes, invalidations and completions run independently.
module FabricReference #(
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
  wire invalid;
  wire [DEPTH-1:0] collecting;
  NativeCollect #(.DEPTH(DEPTH)) collect (
    .is_c(is_c), .a_collect(a_collect[src]), .c_collect(c_collect[src]), .continued(collecting)
  );
  wire continuation;
  wire [W-1:0] entry;
  NativeEntry #(.DEPTH(DEPTH)) select_entry (
    .collecting(collecting), .free_slots(free_slots),
    .entry(entry), .continuation(continuation)
  );
  wire [1:0] end_beat;
  wire c_ack, clean_reply;
  NativeReplyKind reply_kind (
    .is_c(is_c), .continuation(continuation), .op(op),
    .c_ack(c_ack), .clean_reply(clean_reply)
  );
  NativeRequestDecision decision (
    .take(take), .continuation(continuation), .clean_reply(clean_reply),
    .is_c(is_c), .op(op), .at(at), .addr(addr), .sz(sz),
    .reserved(reservations[src]), .reserved_addr(reserved_addr[src]), .reserved_size(reserved_size[src]),
    .out_grant(grant), .out_store(store), .out_pass(sc_pass), .out_fail(sc_fail),
    .out_mutate(mutate), .out_fresh(new_request), .corrupt(corrupt),
    .invalid(invalid), .end_beat(end_beat)
  );

  wire [N-1:0] targets;

  wire [W-1:0] b_slot [0:N-1], i_slot [0:N-1], d_slot [0:N-1];
  wire [N-1:0] b_active, b_sent, i_active, d_active;
  wire [N-1:0] b_fire, i_fire, d_fire;
  wire [N-1:0] e_fire = auto_buffer_out_e_ready & auto_buffer_out_e_valid;
  wire matching_probe;
  NativeProbeMatch match_return (
    .b_active(b_active[src]), .b_sent(b_sent[src]), .b_fire(b_fire[src]),
    .line_match(addr[31:6] == line[b_slot[src]]), .matched(matching_probe)
  );
  wire [DEPTH-1:0] stalled_by_c [0:DEPTH-1];

  genvar h, t, u;
  generate
    for (t=0; t<DEPTH; t=t+1) begin : transactions
      NativeSlotFlags flags (
        .phase(state[t]), .free_slot(free_slots[t]), .issuable(issuable[t])
      );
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
        NativePortRequests masks (
          .phase(state[t]), .evict(eviction[t]), .own(hart[t] == H'(h)),
          .probe(probes[t][h]), .inv(invalidates[t][h]),
          .a_collect(a_collect[h][t]), .c_collect(c_collect[h][t]),
          .b_req(b_req[t]), .i_req(i_req[t]), .d_req(d_req[t])
        );
      end
      NativeEligibility eligibility (
        .a_valid(auto_buffer_out_a_valid[h]), .c_valid(auto_buffer_out_c_valid[h]),
        .a_cont(|a_collect[h]), .c_cont(|c_collect[h]),
        .room(|free_slots[DEPTH-2:0]), .any_free(|free_slots),
        .a_busy(|conflict), .c_busy(|c_conflict), .c_op(auto_buffer_out_c_bits_opcode[h]),
        .allow_a(a_eligible[h]), .allow_c(c_eligible[h])
      );
      wire [W-1:0] b = b_slot[h], d = d_slot[h], inv = i_slot[h];
      assign auto_buffer_out_b_bits_address[h] = {line[b],6'b0};
      assign inv_address[h] = {line[inv],6'b0};
      NativeDFields d_fields (
        .source(source[d]), .idx(4'(d)), .response(response[d]), .size(size[d]), .acquire(acquire[d]),
        .out_source(auto_buffer_out_d_bits_source[h]), .out_sink(auto_buffer_out_d_bits_sink[h]),
        .out_opcode(auto_buffer_out_d_bits_opcode[h]), .out_size(auto_buffer_out_d_bits_size[h])
      );
      assign auto_buffer_out_d_bits_param[h] = 0;
      assign auto_buffer_out_d_bits_denied[h] = denied[d];
      assign auto_buffer_out_d_bits_corrupt[h] = denied[d] && auto_buffer_out_d_bits_opcode[h][0];
      NativeDData d_data (
        .reply(auto_buffer_out_d_bits_opcode[h]), .error(denied[d]), .active(d_active[h]),
        .exclusive(exclusive[d]), .old(result[{d,beat[d]}]),
        .returned(auto_buffer_out_d_bits_data[h]), .exokay(cpu_exokay[h])
      );
      assign auto_buffer_out_e_ready[h] = !reset;

      NativePort #(.DEPTH(DEPTH)) channels (
        .clock(clock), .reset(reset), .take(take), .c_ack(c_ack), .cw(cw[h]),
        .matching_probe(matching_probe),
        .b_req(b_req), .i_req(i_req), .d_req(d_req), .d_beat(beat[d]), .d_last(last[d]),
        .b_ready(auto_buffer_out_b_ready[h]), .i_ready(inv_ready[h]), .d_ready(auto_buffer_out_d_ready[h]),
        .b_slot_q(b_slot[h]), .i_slot_q(i_slot[h]), .d_slot_q(d_slot[h]),
        .b_active_q(b_active[h]), .b_sent_q(b_sent[h]), .i_active_q(i_active[h]), .d_active_q(d_active[h]),
        .b_valid(auto_buffer_out_b_valid[h]), .i_valid(inv_valid[h]), .d_valid(auto_buffer_out_d_valid[h]),
        .b_fire(b_fire[h]), .i_fire(i_fire[h]), .d_fire(d_fire[h])
      );
    end
  endgenerate

  assign auto_buffer_out_b_bits_opcode = {N{3'd6}};
  assign auto_buffer_out_b_bits_param = {N{2'd2}};
  assign auto_buffer_out_b_bits_size = {N{4'd6}};
  assign auto_buffer_out_b_bits_source = PROBE_SOURCES;
  assign auto_buffer_out_b_bits_mask = '1;
  assign auto_buffer_out_b_bits_data = '0;
  assign auto_buffer_out_b_bits_corrupt = '0;

  wire [W-1:0] m;
  wire [W-1:0] r = resp_tag[W-1:0];
  NativeMemoryIssue #(.DEPTH(DEPTH)) memory_issue (
    .clock(clock), .reset(reset), .ready(ready), .issuable(issuable), .m(m), .valid(valid)
  );
  NativeIssueTag #(.DEPTH(DEPTH)) issue_tag (.m(m), .tag(tag));
  NativeCommandFields command (
    .wr(write_op[m]), .payload(payload[{m,beat[m]}]), .mask(mask[{m,beat[m]}]),
    .base_addr(base[m]), .beat_num(beat[m]), .addr(address), .data(wdata), .strobe(wmask)
  );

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
  wire matching_response;
  NativeResponseGate #(.DEPTH(DEPTH)) response_gate (
    .phase(state[r]), .resp_tag(resp_tag), .t(r),
    .response_tag(), .matched(matching_response)
  );
  wire [N-1:0] bad_ack;
  wire [127:0] saved;
  wire save_result;
  NativeResultNext capture_result (
    .old(result[{r,beat[r]}]), .resp_data(resp_data), .reset(reset), .resp_valid(resp_valid),
    .matching_response(matching_response), .wr(write_op[r]), .saved(saved), .we(save_result)
  );
  always @(posedge clock) begin
    if (reset) begin
      fabric_fault <= 0;
    end else begin
      if (take) begin
        if (c_ack && !matching_probe) fabric_fault <= 1;
        if (is_c && (corrupt || !op[2])) fabric_fault <= 1;
      end
      if (resp_valid && (!matching_response || (resp_error && eviction[r]))) fabric_fault <= 1;
      if (save_result) result[{r,beat[r]}] <= saved;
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
      wire delivering, selected, ack;
      wire chosen_entry, mem_sel, response_tag;
      NativeSlotSelect #(.DEPTH(DEPTH)) selects (
        .entry(entry), .m(m), .t(W'(t)), .chosen_entry(chosen_entry), .mem_sel(mem_sel)
      );
      NativeResponseGate #(.DEPTH(DEPTH)) response_gate (
        .phase(state[t]), .resp_tag(resp_tag), .t(W'(t)),
        .response_tag(response_tag), .matched()
      );
      NativeDelivery #(.DEPTH(DEPTH)) delivery (
        .phase(state[t]), .d_active(d_active[port]), .e_fire(e_fire[port]),
        .bad(bad_ack[port]), .t(W'(t)), .d_slot(d_slot[port]), .sink(auto_buffer_out_e_bits_sink[port]),
        .delivering(delivering), .selected(selected), .ack(ack)
      );
      wire [N-1:0] snooped;
      for (h=0; h<N; h=h+1) begin : completed
        NativeSnooped #(.DEPTH(DEPTH)) completion (
          .i_fire(i_fire[h]), .i_slot(i_slot[h]), .t(W'(t)), .snooped(snooped[h])
        );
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
      wire probe_hit;
      NativeProbeHit #(.DEPTH(DEPTH)) probe_ack (
        .c_ack(c_ack), .matching_probe(matching_probe),
        .b_slot(b_slot[src]), .t(W'(t)), .hit(probe_hit)
      );
      wire [3:0] state_n, size_n;
      wire [31:0] base_n;
      wire eviction_n, write_op_n, denied_n, exclusive_n, voluntary_n, acquire_n,
          acked_n, start, cont, update_amo;
      wire [5:0] atomic_op_n;
      wire [1:0] beat_n, last_n;
      wire [2:0] response_n;
      wire [N-1:0] probes_n, invalidates_n;
      wire [127:0] payload_n [0:3];
      wire [15:0] mask_n [0:3];
      NativeSlotControl control (
        .state_q(state_q), .base_q(base_q), .eviction_q(eviction_q), .write_op_q(write_op_q),
        .atomic_op_q(atomic_op_q), .beat_q(beat_q), .last_q(last_q), .size_q(size_q),
        .response_q(response_q), .denied_q(denied_q), .exclusive_q(exclusive_q),
        .voluntary_q(voluntary_q), .acquire_q(acquire_q), .acked_q(acked_q), .reset(reset),
        .take(take), .is_c(is_c), .clean_reply(clean_reply), .continuation(continuation),
        .chosen_entry(chosen_entry), .valid(valid), .ready(ready), .mem_sel(mem_sel),
        .resp_valid(resp_valid), .resp_match(response_tag), .resp_error(resp_error), .ack(ack),
        .selected(selected), .d_accept(d_fire[port]), .stalled(|stalled_by_c[t]),
        .probes_pending(|probes_q), .inv_pending(|invalidates_q), .sc_pass(sc_pass),
        .corrupt(corrupt), .op(op), .at(at), .sz(sz), .addr(addr), .grant(grant), .store(store),
        .invalid(invalid), .end_beat(end_beat), .state_n(state_n), .base_n(base_n),
        .eviction_n(eviction_n), .write_op_n(write_op_n), .atomic_op_n(atomic_op_n),
        .beat_n(beat_n), .last_n(last_n), .size_n(size_n), .response_n(response_n),
        .denied_n(denied_n), .exclusive_n(exclusive_n), .voluntary_n(voluntary_n),
        .acquire_n(acquire_n), .acked_n(acked_n), .start(start), .cont(cont),
        .update_amo(update_amo)
      );
      for (h=0; h<N; h=h+1) begin : targets_next
        NativeTargetUpdate target (
          .reset(reset), .state_q(state_q), .take(take), .probe_hit(probe_hit),
          .probes_q(probes_q[h]), .invalidates_q(invalidates_q[h]), .snooped(snooped[h]),
          .cw(cw[h]), .start(start), .is_c(is_c), .addr(addr), .op(op), .invalid(invalid),
          .sc_fail(sc_fail), .targets(targets[h]), .grant(grant), .aw(aw[h]), .mutate(mutate),
          .WT(WT[h]), .probes_n(probes_n[h]), .invalidates_n(invalidates_n[h])
        );
      end
      for (u=0; u<4; u=u+1) begin : words_next
        NativeWordUpdate word_update (
          .start(start), .cont(cont), .update_amo(update_amo), .beat_q(beat_q), .lane(2'(u)),
          .payload_q(payload_q[u]), .mask_q(mask_q[u]), .data(data), .enables(enables),
          .modified(modified), .payload_n(payload_n[u]), .mask_n(mask_n[u])
        );
        always @(posedge clock) begin
          payload_q[u] <= payload_n[u];
          mask_q[u] <= mask_n[u];
        end
      end
      always @(posedge clock) begin
        if (start) hart_q <= src;
        state_q <= state_n;
        base_q <= base_n;
        eviction_q <= eviction_n;
        write_op_q <= write_op_n;
        atomic_op_q <= atomic_op_n;
        beat_q <= beat_n;
        last_q <= last_n;
        size_q <= size_n;
        response_q <= response_n;
        denied_q <= denied_n;
        exclusive_q <= exclusive_n;
        voluntary_q <= voluntary_n;
        acquire_q <= acquire_n;
        acked_q <= acked_n;
        probes_q <= probes_n;
        invalidates_q <= invalidates_n;
      end
    end
  endgenerate

endmodule
