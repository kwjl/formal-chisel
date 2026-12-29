// Only connect instances of the manager's RTL primitives here.
// One arbitrary target bit and one arbitrary sector share slot control.
module SlotView (
  input wire [3:0] state_q, size_q, sz,
  input wire [31:0] base_q, addr,
  input wire eviction_q, write_op_q, denied_q, exclusive_q, voluntary_q, acquire_q,
      acked_q, probes_q, invalidates_q, reset, take, is_c,
      clean_reply, continuation, chosen_entry, valid, ready, mem_sel,
      resp_valid, resp_match, resp_error, ack, selected, d_accept,
      probe_hit, snooped, cw, stalled, probes_pending, inv_pending,
      sc_pass, corrupt, targets, aw, WT,
  input wire [5:0] atomic_op_q, at,
  input wire [1:0] beat_q, last_q, lane,
  input wire [2:0] response_q, op,
  input wire [127:0] payload_q, data, modified,
  input wire [15:0] mask_q, enables,
  output wire [3:0] state_n, size_n,
  output wire [31:0] base_n,
  output wire eviction_n, write_op_n, denied_n, exclusive_n, voluntary_n, acquire_n,
      acked_n, probes_n, invalidates_n,
  output wire [5:0] atomic_op_n,
  output wire [1:0] beat_n, last_n,
  output wire [2:0] response_n,
  output wire [127:0] payload_n,
  output wire [15:0] mask_n
);
  wire new_request, grant, store, sc_fail, mutate, invalid,
      start, cont, update_amo;
  wire [1:0] end_beat;
  NativeOperation fields (.*);
  NativeSlotControl control (.*);
  NativeTargetUpdate target (.*);
  NativeWordUpdate word_update (.*);
endmodule

module SectorView (
  input wire [127:0] old, resp_data, payload,
  input wire reset, resp_valid, matching_response, wr, error, active,
      exclusive,
  input wire [15:0] mask,
  input wire [31:0] base_addr,
  input wire [1:0] beat_num,
  input wire [2:0] reply,
  output wire [127:0] saved, data, returned,
  output wire [15:0] strobe,
  output wire [31:0] addr,
  output wire exokay
);
  wire we;
  NativeCommandFields command (.*);
  NativeDData d_data (.*);
  NativeResultNext capture_result (.*);
endmodule


module GateView #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [3:0] phase,
  input wire probe, inv, own, i_fire, d_active, e_fire, bad,
  input wire [W-1:0] t, i_slot, d_slot,
  input wire [3:0] sink,
  output wire free_slot, issuable, b_req, i_req, d_req,
  output wire snooped, delivering, selected, ack
);
  NativeSlotFlags flags (.phase(phase), .free_slot(free_slot), .issuable(issuable));
  NativePortRequests requests (
    .phase(phase), .evict(1'b0), .own(own), .probe(probe), .inv(inv),
    .a_collect(), .c_collect(), .b_req(b_req), .i_req(i_req), .d_req(d_req)
  );
  NativeSnooped #(.DEPTH(DEPTH)) completion (
    .i_fire(i_fire), .t(t), .i_slot(i_slot), .snooped(snooped)
  );
  NativeDelivery #(.DEPTH(DEPTH)) delivery (
    .phase(phase), .d_active(d_active), .e_fire(e_fire), .bad(bad), .t(t),
    .d_slot(d_slot), .sink(sink), .delivering(delivering), .selected(selected), .ack(ack)
  );
endmodule

module DecodeView #(
  parameter integer DEPTH = 8, localparam integer W = $clog2(DEPTH)
) (
  input wire [3:0] phase,
  input wire evict, same_hart, take, is_c, continuation,
  input wire [2:0] op,
  input wire [W-1:0] entry, m, t,
  input wire [3:0] resp_tag,
  output wire continued, clean_reply, c_ack, free_slot, chosen_entry, capture, mem_sel,
  output wire [3:0] tag,
  output wire matched
);
  wire a_collect, c_collect;
  NativePortRequests requests (
    .phase(phase), .evict(evict), .own(same_hart), .probe(1'b0), .inv(1'b0),
    .a_collect(a_collect), .c_collect(c_collect), .b_req(), .i_req(), .d_req()
  );
  NativeCollect collect (
    .is_c(is_c), .a_collect(a_collect), .c_collect(c_collect), .continued(continued)
  );
  NativeSlotFlags flags (.phase(phase), .free_slot(free_slot), .issuable());
  NativeReplyKind reply_kind (
    .is_c(is_c), .continuation(continuation), .op(op),
    .c_ack(c_ack), .clean_reply(clean_reply)
  );
  NativeSlotSelect #(.DEPTH(DEPTH)) selects (
    .entry(entry), .m(m), .t(t), .chosen_entry(chosen_entry), .mem_sel(mem_sel)
  );
  NativeCapture capture_enable (
    .take(take), .clean_reply(clean_reply), .chosen_entry(chosen_entry),
    .continuation(continuation), .capture(capture)
  );
  NativeIssueTag #(.DEPTH(DEPTH)) issue_tag (.m(m), .tag(tag));
  NativeResponseGate #(.DEPTH(DEPTH)) response_gate (
    .phase(phase), .resp_tag(resp_tag), .t(t), .response_tag(), .matched(matched)
  );
endmodule
