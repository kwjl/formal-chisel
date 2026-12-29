"""Certify the AMO data path of a delivered native fabric.

Inputs to each combinational cone are samples at explicit cuts. The ALU
observes the addressed slot at a RAM read completion, the AXI command
encoder an issued first beat, and the completion decoder a
tag-matched D reply. Derive the arithmetic and dispatch from the actual
RTL via CIRCT, then prove the architectural properties in Lean.
"""

import re
from pathlib import Path

from comb_proof import extract

FORMAL = Path(__file__).resolve().parents[2] / "formal"


def _source(path):
    return re.sub(r"//[^\n]*|/\*.*?\*/", "", path.read_text(), flags=re.DOTALL)


def _one(src, pattern):
    matches = re.findall(pattern, src)
    if len(matches) != 1:
        raise ValueError(f"expected one RTL definition for {pattern}")
    return matches[0]


def _check(src, *fragments):
    # Wiring and clocked assignments on either side of each cut.
    flat = " ".join(src.split())
    for fragment in fragments:
        if flat.count(fragment) != 1:
            raise ValueError(f"unexpected atomic datapath wiring at {fragment}")


def alu(src):
    body = _one(src, r"function automatic \[127:0\] modify\([^;]*;[\s\S]*?endfunction")
    _check(
        src,
        "reg [31:0] base_q;",
        "reg [3:0] state_q, size_q, source_q;",
        "reg [5:0] atomic_op_q;",
        "reg [127:0] payload_q [0:3];",
        "reg [15:0] mask_q [0:3];",
        "input wire [127:0] resp_data,",
        "output wire [127:0] wdata,",
        "output wire [15:0] wmask,",
        "wire [1:0] lane_select [0:DEPTH-1];",
        "wire [DEPTH-1:0] signed_word;",
        "assign base[t] = base_q;",
        "assign size[t] = size_q;",
        "assign beat[t] = beat_q;",
        "assign write_op[t] = write_op_q;",
        "assign atomic_op[t] = atomic_op_q;",
        "assign payload[4*t+u] = payload_q[u];",
        "assign mask[4*t+u] = mask_q[u];",
        "if (atomic_op_q[5] && !write_op_q && !resp_error) begin payload_q[0] <= modified;",
        "if (resp_valid && matching_response && !write_op[r]) result[{r,beat[r]}] <= resp_data;",
    )
    lane = _one(src, r"assign lane_select\[t\] = ([^;]+);")
    sign = _one(src, r"assign signed_word\[t\] = ([^;]+);")
    expr = _one(src, r"wire \[127:0\] modified = ([^;]+);")
    for lhs, rhs in (
        ("payload[{r,2'b0}]", "operand"),
        ("size[r]", "size_q"),
        ("atomic_op[r]", "atomic_op_q"),
        ("lane_select[r]", "lane_select"),
        ("signed_word[r]", "signed_word"),
    ):
        expr = expr.replace(lhs, rhs)
    rtl = f"""module AtomicALU(input wire [127:0] resp_data, operand, input wire [31:0] base_q,
        input wire [3:0] size_q, input wire [5:0] atomic_op_q, output wire [127:0] modified);
      {body}
      wire [1:0] lane_select = {lane};
      wire signed_word = {sign};
      assign modified = {expr};
    endmodule"""
    return extract(
        rtl,
        "AtomicALU",
        {"resp_data": 128, "operand": 128, "base_q": 32, "size_q": 4, "atomic_op_q": 6},
        {"modified": 128},
        "modified",
    )


def request(src):
    # Sample a first beat at issue, after AR/AW selection. Use
    # the original wires for burst checks, strobes and allocation policy.
    constants = _one(
        src,
        r"localparam \[1:0\] FIXED=[^;]+;\s+localparam \[1:0\] OKAY=[^;]+;\s+localparam \[2:0\] PUT_PARTIAL=[^;]+;",
    )
    body = _one(src, r"wire pair_read = [\s\S]*?wire allocate = [^;]+;")
    # Handshake outputs do not feed the data path.
    body = re.sub(r"assign pop_(?:aw|ar|w) = [^;]+;", "", body)
    setup = "\n".join(
        _one(src, rf"wire {wire} = [^;]+;") for wire in ("returns_old", "amo", "push_r", "push_b")
    )
    assign = _one(src, r"if \(allocate\) begin\s+([\s\S]+?)\s+reserved\[source\] <= 1;")
    # The source tag itself is an independent input to the reorder logic.
    assign = re.sub(r"auto_buffer_out_a_bits_source <= [^;]+;", "", assign)
    assign = re.sub(r"(\w+) <= ", r"assign \1 = ", assign)
    rtl = f"""module AtomicRequest(
        input wire wt_mode, writing, locked, input wire [63:0] start, input wire [2:0] size,
        input wire [1:0] burst, input wire [5:0] atop, input wire [7:0] w_mask,
        input wire [63:0] w_data, input wire [7:0] len, input wire w_last,
        output wire [191:0] command);
      wire signed [31:0] WT = {{31'b0,wt_mode}};
      localparam [7:0] index = 0;
      localparam issue = 1'b1;
      {constants}
      {setup}
      {body}
      wire [5:0] atomic;
      wire [2:0] auto_buffer_out_a_bits_opcode;
      wire [3:0] auto_buffer_out_a_bits_size;
      wire [31:0] auto_buffer_out_a_bits_address;
      wire [15:0] auto_buffer_out_a_bits_mask;
      wire [127:0] auto_buffer_out_a_bits_data;
      {assign}
      assign command = {{allocate,push_r,push_b,atomic,auto_buffer_out_a_bits_opcode,
                         auto_buffer_out_a_bits_size,auto_buffer_out_a_bits_address,
                         auto_buffer_out_a_bits_mask,auto_buffer_out_a_bits_data}};
    endmodule"""
    return extract(
        rtl,
        "AtomicRequest",
        {
            "wt_mode": 1,
            "writing": 1,
            "locked": 1,
            "start": 64,
            "size": 3,
            "burst": 2,
            "atop": 6,
            "w_mask": 8,
            "w_data": 64,
            "len": 8,
            "w_last": 1,
        },
        {"command": 192},
        "issue",
    )


def response(src):
    # Evaluate the registered status and data inputs on a matched D reply.
    # Inputs include the metadata retained for its source and the SC result.
    constants = _one(src, r"localparam \[1:0\] OKAY=[^;]+;\s+localparam \[2:0\] PUT_PARTIAL=[^;]+;")
    failed = _one(src, r"wire failed = [^;]+;")
    b = _one(src, r"b_status\[result_slot\] <= ([^;]+);")
    r = _one(src, r"r_status\[rd_slot\] <= ([^;]+);")
    data = _one(src, r"r_data\[rd_slot\] <= ([^;]+);")
    rtl = f"""module AtomicReply(input wire is_write, is_amo, is_exclusive, exclusive_ok, upper,
        input wire [2:0] expected_size, input wire auto_buffer_out_d_bits_denied, auto_buffer_out_d_bits_corrupt,
        input wire [2:0] auto_buffer_out_d_bits_opcode, input wire [3:0] auto_buffer_out_d_bits_size,
        input wire [1:0] auto_buffer_out_d_bits_param, input wire [127:0] auto_buffer_out_d_bits_data,
        output wire [67:0] packet);
      {constants}
      {failed}
      wire [1:0] b = {b};
      wire [1:0] r = {r};
      wire [63:0] data = {data};
      assign packet = {{b,r,data}};
    endmodule""".replace("[tag]", "")
    return extract(
        rtl,
        "AtomicReply",
        {
            "is_write": 1,
            "is_amo": 1,
            "is_exclusive": 1,
            "exclusive_ok": 1,
            "upper": 1,
            "expected_size": 3,
            "auto_buffer_out_d_bits_denied": 1,
            "auto_buffer_out_d_bits_corrupt": 1,
            "auto_buffer_out_d_bits_opcode": 3,
            "auto_buffer_out_d_bits_size": 4,
            "auto_buffer_out_d_bits_param": 2,
            "auto_buffer_out_d_bits_data": 128,
        },
        {"packet": 68},
        "reply",
    )


def _bridge(src):
    _check(
        src,
        "localparam integer CMD = ID_BITS + 64 + 8 + 3 + 2 + 1;",
        "assign {id, start, len, size, burst, locked} = writing ? aw_head : ar_head;",
        ".payload({io_axi_arid, io_axi_araddr, io_axi_arlen, io_axi_arsize, io_axi_arburst, io_axi_arlock}),",
        ".payload({WT != 0 ? io_axi_awatop : 6'd0, io_axi_awid, io_axi_awaddr, io_axi_awlen, io_axi_awsize, io_axi_awburst, io_axi_awlock}),",
        ".payload({io_axi_wdata, io_axi_wstrb, io_axi_wlast}),",
        ".head(ar_head)",
        ".head({atop,aw_head})",
        ".head({w_data, w_mask, w_last})",
        "assign auto_buffer_out_a_bits_param = 0;",
        "assign auto_buffer_out_a_bits_corrupt = 0;",
        "if (a_open) a_valid <= allocate;",
        "is_write[source] <= writing;",
        "upper[source] <= address[3];",
        "expected_size[source] <= pair_read ? 3'd4 : size;",
        "is_exclusive[source] <= locked;",
        "is_amo[source] <= amo;",
        "if (reply) begin reserved[tag] <= 0; if (is_write[tag]) begin b_status[result_slot] <=",
        "if (!is_write[tag] || is_amo[tag]) begin r_status[rd_slot] <=",
        "b_done[result_slot] <= 1;",
        "r_done[rd_slot] <= 1;",
    )
    return (
        request(src)
        + response(src)
        + """
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem request_correct : IssuesAtomics issue := by
  unfold IssuesAtomics
  intro wr lk a sz burst op data hk hram hsz hb ha
  unfold supported at hk
  unfold issue axiStrobe strobes
  bv_decide

theorem writeback_correct : AtomicWrites issue modified :=
  atomic_writes request_correct modified_correct

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem only_valid : OnlyValid issue := by
  unfold OnlyValid
  intro wt wr lk a sz burst op data mask len last hk ha
  unfold issue at ha
  unfold supported axiStrobe
  bv_decide

theorem reply_correct : DecodesReply reply := by
  unfold DecodesReply
  intros
  unfold reply
  bv_decide
"""
    )


def certificate(out):
    proof = (FORMAL / "Atomic.lean").read_text().removeprefix("import Std")
    proof += "\nnamespace AtomicRTL\n" + alu(_source(out / "NativeFabric.sv"))
    proof += """
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem modified_correct : ImplementsALU modified := by
  unfold ImplementsALU
  intro old operand addr size op hsize halign
  unfold modified masked architectural execute laneMask delta
  bv_decide
"""
    bridge = out / "NativeAXI4TL.sv"
    if bridge.is_file():
        proof += _bridge(_source(bridge))
    return proof + "\nend AtomicRTL\n"
