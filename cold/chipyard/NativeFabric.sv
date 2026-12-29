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

// Standalone proof boundaries shared by the manager and CIRCT verification.
module NativeSlotTag (
  input wire clock, reset, take, clean_reply, chosen_entry, continuation, is_c,
  input wire [3:0] a_src, c_src,
  output wire [3:0] source
);
  // A free slot's source is unspecified until the first accepted beat.
  reg [3:0] source_q;
  wire capture;
  NativeCapture capture_enable (
    .take(take), .clean_reply(clean_reply), .chosen_entry(chosen_entry),
    .continuation(continuation), .capture(capture)
  );
  always @(posedge clock) begin
    if (!reset && capture)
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
  output wire out_grant, out_store, out_pass, out_fail, out_mutate, out_fresh,
  input wire corrupt, output wire invalid, output wire [1:0] end_beat
);
  assign out_pass = reserved && reserved_addr == addr && reserved_size == sz;
  NativeOperation fields (
    .take(take), .continuation(continuation), .clean_reply(clean_reply),
    .is_c(is_c), .op(op), .at(at), .addr(addr), .sz(sz), .sc_pass(out_pass),
    .corrupt(corrupt), .grant(out_grant), .store(out_store), .sc_fail(out_fail),
    .mutate(out_mutate), .new_request(out_fresh), .invalid(invalid), .end_beat(end_beat)
  );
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

// The same priority encoder arbitrates continuation, admission and rotation.
module NativeFirst #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [DEPTH-1:0] mask,
  output wire [W-1:0] choice
);
  function automatic [W-1:0] select_slot(input [DEPTH-1:0] mask);
    integer k;
    begin
      select_slot = '0;
      for (k=DEPTH-1; k>=0; k=k-1)
        if (mask[k]) select_slot = W'(k);
    end
  endfunction
  assign choice = select_slot(mask);
endmodule

module NativeEntry #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [DEPTH-1:0] collecting, free_slots,
  output wire [W-1:0] entry,
  output wire continuation
);
  assign continuation = |collecting;
  NativeFirst #(.DEPTH(DEPTH)) priority_entry (
    .mask(continuation ? collecting : free_slots), .choice(entry)
  );
endmodule

module NativeRotate #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [DEPTH-1:0] mask,
  input wire [W-1:0] start,
  output wire [W-1:0] pick
);
  wire [DEPTH-1:0] upper = mask & ({DEPTH{1'b1}} << start);
  NativeFirst #(.DEPTH(DEPTH)) priority_rotated (
    .mask((|upper) ? upper : mask), .choice(pick)
  );
endmodule

module NativeProbeMatch (
  input wire b_active, b_sent, b_fire, line_match,
  output wire matched
);
  assign matched = b_active && (b_sent || b_fire) && line_match;
endmodule

module NativeProbeHit #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire c_ack, matching_probe,
  input wire [W-1:0] b_slot, t,
  output wire hit
);
  assign hit = c_ack && matching_probe && b_slot == t;
endmodule

module NativeHandshake (
  input wire b_active, b_sent, i_active, d_active, reset, b_ready, i_ready, d_ready,
  output wire b_valid, i_valid, d_valid, b_fire, i_fire, d_fire
);
  assign b_valid = !reset && b_active && !b_sent;
  assign i_valid = !reset && i_active;
  assign d_valid = !reset && d_active;
  assign b_fire = b_valid && b_ready;
  assign i_fire = i_valid && i_ready;
  assign d_fire = d_valid && d_ready;
endmodule

// Hold each selected channel stable through arbitrary backpressure.
// Only the winning C port can retire a matching B probe.
module NativePort #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire clock, reset, take, c_ack, cw, matching_probe,
  input wire b_ready, i_ready, d_ready,
  input wire [DEPTH-1:0] b_req, i_req, d_req,
  input wire [1:0] d_beat, d_last,
  output reg [W-1:0] b_slot_q, i_slot_q, d_slot_q,
  output reg b_active_q, b_sent_q, i_active_q, d_active_q,
  output wire b_valid, i_valid, d_valid, b_fire, i_fire, d_fire
);
  wire [W-1:0] next_b, next_i, next_d;
  NativeRotate #(.DEPTH(DEPTH)) rotate_b (.mask(b_req), .start(b_slot_q+1'b1), .pick(next_b));
  NativeRotate #(.DEPTH(DEPTH)) rotate_i (.mask(i_req), .start(i_slot_q+1'b1), .pick(next_i));
  NativeRotate #(.DEPTH(DEPTH)) rotate_d (.mask(d_req), .start(d_slot_q+1'b1), .pick(next_d));
  NativeHandshake handshake (
    .b_active(b_active_q), .b_sent(b_sent_q), .i_active(i_active_q), .d_active(d_active_q),
    .reset(reset), .b_ready(b_ready), .i_ready(i_ready), .d_ready(d_ready),
    .b_valid(b_valid), .i_valid(i_valid), .d_valid(d_valid),
    .b_fire(b_fire), .i_fire(i_fire), .d_fire(d_fire)
  );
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
      if (b_fire) b_sent_q <= 1;
      if (take && c_ack && matching_probe && cw) b_active_q <= 0;
      if (!i_active_q && |i_req) begin
        i_slot_q <= next_i;
        i_active_q <= 1;
      end
      if (i_fire) i_active_q <= 0;
      if (!d_active_q && |d_req) begin
        d_slot_q <= next_d;
        d_active_q <= 1;
      end
      if (d_fire && d_beat == d_last) d_active_q <= 0;
    end
  end
endmodule

// Hold the issued address while stalled and advance only on acceptance.
module NativeMemoryIssue #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire clock, reset, ready,
  input wire [DEPTH-1:0] issuable,
  output wire [W-1:0] m,
  output wire valid
);
  reg mem_busy;
  reg [W-1:0] chosen, cursor;
  wire [W-1:0] pick;
  NativeRotate #(.DEPTH(DEPTH)) rotate_m (.mask(issuable), .start(cursor), .pick(pick));
  assign m = mem_busy ? chosen : pick;
  assign valid = !reset && (mem_busy || |issuable);
  always @(posedge clock) begin
    if (reset) begin
      mem_busy <= 0;
      cursor <= 0;
    end else if (valid) begin
      chosen <= m;
      mem_busy <= !ready;
      if (ready) cursor <= m + 1'b1;
    end
  end
endmodule

module NativeOperation (
  input wire take, continuation, clean_reply, is_c, corrupt, sc_pass,
  input wire [2:0] op,
  input wire [5:0] at,
  input wire [3:0] sz,
  input wire [31:0] addr,
  output wire new_request, grant, store, sc_fail, mutate, invalid,
  output wire [1:0] end_beat
);
  localparam [2:0] PUT=0, PARTIAL=1, BLOCK=6, PERM=7;
  localparam [5:0] LR=1, SC=2, SWAP=6'h30;
  assign grant = !is_c && (op == BLOCK || op == PERM);
  assign store = !is_c && (op == PUT || op == PARTIAL);
  assign sc_fail = at == SC && !sc_pass;
  assign mutate = !is_c && !sc_fail && (store || grant || at[5]);
  assign new_request = take && !continuation && !clean_reply;
  wire invalid_atomic = at != 0 && (!addr[31] || (sz != 2 && sz != 3) ||
       (addr[1:0] != 0 || (sz == 3 && addr[2])) ||
       !(at == LR || at == SC || at == SWAP || at[5:3] == 3'b100));
  assign invalid = corrupt || sz > 6 || invalid_atomic ||
                 (!is_c && (op == 2 || op == 3 || (grant && (!addr[31] || sz != 6))));
  assign end_beat = sz == 6 ? 2'd3 : sz == 5 ? 2'd1 : 2'd0;
endmodule

module NativeSlotControl (
  input wire [3:0] state_q, size_q, sz,
  input wire [31:0] base_q, addr,
  input wire eviction_q, write_op_q, denied_q, exclusive_q, voluntary_q, acquire_q,
      acked_q, reset, take, is_c, clean_reply, continuation,
      chosen_entry, valid, ready, mem_sel, resp_valid, resp_match,
      resp_error, ack, selected, d_accept, stalled, probes_pending,
      inv_pending, sc_pass, corrupt, grant, store, invalid,
  input wire [5:0] atomic_op_q, at,
  input wire [1:0] beat_q, last_q, end_beat,
  input wire [2:0] response_q, op,
  output reg [3:0] state_n, size_n,
  output reg [31:0] base_n,
  output reg eviction_n, write_op_n, denied_n, exclusive_n, voluntary_n, acquire_n,
      acked_n, start, cont, update_amo,
  output reg [5:0] atomic_op_n,
  output reg [1:0] beat_n, last_n,
  output reg [2:0] response_n
);
  localparam [3:0] FREE=0, COLLECT=1, SNOOP=2, ISSUE=3, WAIT_MEM=4,
                   COMPLETE=5, DELIVER=6, WAIT_E=7;
  localparam [2:0] PUT=0, PARTIAL=1, GET=4, HINT=5, BLOCK=6, PERM=7;
  localparam [5:0] LR=1, SC=2, SWAP=6'h30;
  always @* begin
    state_n = state_q;
    base_n = base_q;
    eviction_n = eviction_q;
    write_op_n = write_op_q;
    atomic_op_n = atomic_op_q;
    beat_n = beat_q;
    last_n = last_q;
    size_n = size_q;
    response_n = response_q;
    denied_n = denied_q;
    exclusive_n = exclusive_q;
    voluntary_n = voluntary_q;
    acquire_n = acquire_q;
    acked_n = acked_q;
    start = 0;
    cont = 0;
    update_amo = 0;
    if (reset) state_n = FREE;
    else begin
      if (state_q == SNOOP) begin
        if (!probes_pending && !inv_pending && !stalled &&
            !(take && is_c && addr[31:6] == base_q[31:6])) begin
          state_n = denied_q || response_q == 2 || response_q == 4 ||
                      (atomic_op_q == SC && !exclusive_q) ? COMPLETE : ISSUE;
        end
      end
      if (valid && ready && mem_sel) state_n = WAIT_MEM;
      if (take && !clean_reply && chosen_entry) begin
        if (continuation) begin
          cont = 1;
          if (corrupt && !is_c) denied_n = 1;
          if (beat_q == last_q) begin
            state_n = is_c ? ISSUE : SNOOP;
            beat_n = 0;
          end else beat_n = beat_q + 1'b1;
        end else begin
          start = 1;
          base_n = addr;
          size_n = sz;
          eviction_n = is_c;
          voluntary_n = is_c && op[1];
          write_op_n = is_c || store;
          acquire_n = grant;
          acked_n = 0;
          denied_n = !is_c && invalid;
          atomic_op_n = at;
          exclusive_n = at == LR || (at == SC && sc_pass);
          response_n = is_c ? 3'd6 : op == BLOCK ? 3'd5 : op == PERM ? 3'd4 :
                             op == HINT ? 3'd2 : store ? 3'd0 : 3'd1;
          beat_n = 0;
          last_n = (op == PERM && !is_c) || (is_c && !op[0]) || (!is_c && op == HINT)
                         ? 0 : end_beat;
          if (is_c && !op[0]) state_n = COMPLETE;
          else if (end_beat != 0 && (is_c || store)) begin
            beat_n = 1;
            state_n = COLLECT;
          end else state_n = is_c ? ISSUE : SNOOP;
        end
      end
      if (resp_valid && resp_match && state_q == WAIT_MEM) begin
        if (resp_error && !eviction_q) denied_n = 1;
        if (atomic_op_q[5] && !write_op_q && !resp_error) begin
          // Keep the line locked across both phases of a read-modify-write.
          update_amo = 1;
          write_op_n = 1;
          state_n = ISSUE;
        end else if (beat_q != last_q) begin
          beat_n = beat_q + 1'b1;
          state_n = ISSUE;
        end else begin
          beat_n = 0;
          if (write_op_q) last_n = 0;
          if (eviction_q && !voluntary_q) state_n = FREE;
          else state_n = COMPLETE;
        end
      end
      if (ack) begin
        acked_n = 1;
        if (state_q == WAIT_E) state_n = FREE;
      end
      if (selected) begin
        if (state_q == COMPLETE) state_n = DELIVER;
        if (d_accept) begin
          if (beat_q != last_q) beat_n = beat_q + 1'b1;
          else state_n = acquire_q && !acked_q && !ack ? WAIT_E : FREE;
        end
      end
    end
  end
endmodule

module NativeTargetUpdate (
  input wire reset, take, probe_hit, probes_q, invalidates_q, snooped,
      cw, start, is_c, invalid, sc_fail, targets,
      grant, aw, mutate, WT,
  input wire [3:0] state_q,
  input wire [31:0] addr,
  input wire [2:0] op,
  output reg probes_n, invalidates_n
);
  localparam [3:0] SNOOP=2;
  localparam [2:0] HINT=5;
  always @* begin
    probes_n = probes_q;
    invalidates_n = invalidates_q;
    if (!reset && state_q == SNOOP) begin
      invalidates_n = invalidates_q & ~snooped;
      if (take && probe_hit) probes_n = probes_q & ~cw;
    end
    if (start) begin
      probes_n = !is_c && addr[31] && op != HINT && !invalid && !sc_fail
                   ? targets & ~(grant ? aw : 1'b0) : 1'b0;
      invalidates_n = mutate && addr[31] && !invalid ? WT : 1'b0;
    end
  end
endmodule

module NativeWordUpdate (
  input wire start, cont, update_amo,
  input wire [1:0] beat_q, lane,
  input wire [127:0] payload_q, data, modified,
  input wire [15:0] mask_q, enables,
  output reg [127:0] payload_n,
  output reg [15:0] mask_n
);
  always @* begin
    payload_n = payload_q;
    mask_n = mask_q;
    if ((cont && lane == beat_q) || (start && lane == 0)) begin
      payload_n = data;
      mask_n = enables;
    end
    if (update_amo && lane == 0) payload_n = modified;
  end
endmodule

module NativeCommandFields (
  input wire wr,
  input wire [127:0] payload,
  input wire [15:0] mask,
  input wire [31:0] base_addr,
  input wire [1:0] beat_num,
  output wire [127:0] data,
  output wire [15:0] strobe,
  output wire [31:0] addr
);
  assign addr = base_addr + {26'd0,beat_num,4'b0};
  assign data = payload;
  assign strobe = wr ? mask : 0;
endmodule

module NativeDData (
  input wire [2:0] reply,
  input wire error, active, exclusive,
  input wire [127:0] old,
  output wire [127:0] returned,
  output wire exokay
);
  assign returned = reply[0] && !error ? old : 0;
  assign exokay = active && exclusive && !error;
endmodule

module NativeResultNext (
  input wire [127:0] old, resp_data,
  input wire reset, resp_valid, matching_response, wr,
  output wire [127:0] saved,
  output wire we
);
  assign we = !reset && resp_valid && matching_response && !wr;
  assign saved = we ? resp_data : old;
endmodule


module NativeSlotFlags (
  input wire [3:0] phase,
  output wire free_slot, issuable
);
  localparam [3:0] FREE=0, ISSUE=3;
  assign free_slot = phase == FREE;
  assign issuable = phase == ISSUE;
endmodule

module NativePortRequests (
  input wire [3:0] phase,
  input wire evict, own, probe, inv,
  output wire a_collect, c_collect, b_req, i_req, d_req
);
  localparam [3:0] COLLECT=1, SNOOP=2, COMPLETE=5;
  assign a_collect = phase == COLLECT && !evict && own;
  assign c_collect = phase == COLLECT && evict && own;
  assign b_req = phase == SNOOP && probe;
  assign i_req = phase == SNOOP && inv;
  assign d_req = phase == COMPLETE && own;
endmodule

module NativeCollect #(parameter integer DEPTH = 1) (
  input wire is_c,
  input wire [DEPTH-1:0] a_collect, c_collect,
  output wire [DEPTH-1:0] continued
);
  assign continued = is_c ? c_collect : a_collect;
endmodule

module NativeReplyKind (
  input wire is_c, continuation, input wire [2:0] op,
  output wire c_ack, clean_reply
);
  assign c_ack = is_c && !op[1] && !continuation;
  assign clean_reply = c_ack && !op[0];
endmodule

module NativeCapture (
  input wire take, clean_reply, chosen_entry, continuation,
  output wire capture
);
  assign capture = take && !clean_reply && chosen_entry && !continuation;
endmodule

module NativeDelivery #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [3:0] phase,
  input wire d_active, e_fire, bad,
  input wire [W-1:0] t, d_slot,
  input wire [3:0] sink,
  output wire delivering, selected, ack
);
  localparam [3:0] COMPLETE=5, DELIVER=6, WAIT_E=7;
  assign delivering = phase == COMPLETE || phase == DELIVER;
  assign selected = delivering && d_active && d_slot == t;
  assign ack = (delivering || phase == WAIT_E) && e_fire && !bad && sink == 4'(t);
endmodule

module NativeSnooped #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire i_fire, input wire [W-1:0] t, i_slot, output wire snooped
);
  assign snooped = i_fire && i_slot == t;
endmodule

module NativeSlotSelect #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [W-1:0] entry, m, t,
  output wire chosen_entry, mem_sel
);
  assign chosen_entry = entry == t;
  assign mem_sel = m == t;
endmodule

module NativeIssueTag #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [W-1:0] m,
  output wire [3:0] tag
);
  assign tag = 4'(m);
endmodule

module NativeResponseGate #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [3:0] phase, resp_tag,
  input wire [W-1:0] t,
  output wire response_tag, matched
);
  localparam [3:0] WAIT_MEM=4;
  assign response_tag = resp_tag == 4'(t);
  assign matched = response_tag && phase == WAIT_MEM;
endmodule
