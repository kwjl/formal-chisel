"""Extract AXI4-to-TL issue, source and registered preference transitions.

Response FIFO fullness, queue heads and local error completion are inputs.
All CPU bridge source widths are verified, independently of ID_BITS.
"""

import re

from fabric_proof import FORMAL, bits, cone, equation, one, replace, wire


def arbitration(sv):
    inputs = bits(
        "reset a_valid prefer_write ar_valid aw_valid w_valid r_full b_full local_completion "
        "source_full wt_mode auto_buffer_out_a_ready"
    ) | {"read_index": 8, "atop": 6}
    outputs = bits(
        "next_valid next_prefer selected_read selected_write reserves_read reserves_write "
        "live_a owns_source write_dir"
    )
    names = (
        "a_open",
        "can_read",
        "returns_old",
        "can_write",
        "writing",
        "issue",
        "amo",
        "push_r",
        "push_b",
        "allocate",
    )
    body = "\n".join(wire(sv, name) for name in names)
    body = replace(
        body,
        [
            ("r_count[PTR]", "r_full"),
            ("b_count[PTR]", "b_full"),
            ("(&reserved)", "source_full"),
            ("WT != 0", "wt_mode"),
        ],
    )
    reset = one(r"^      (prefer_write <= [^;]+;\s+a_valid <= [^;]+;)", sv)
    update = one(
        r"^      (if \([^\n]+\) a_valid <= [^;]+;\s+if \([^\n]+\) prefer_write <= [^;]+;)",
        sv,
    )
    block = f"if (reset) begin {reset} end else begin {update} end"
    block = replace(
        block, [("a_valid <=", "next_valid ="), ("prefer_write <=", "next_prefer =")]
    )
    body += f"""
always_comb begin
  next_valid = a_valid;
  next_prefer = prefer_write;
  {block}
end
assign selected_read = issue && !writing;
assign selected_write = issue && writing;
assign reserves_read = push_r;
assign reserves_write = push_b;
assign live_a = {equation(sv, "auto_buffer_out_a_valid")};
assign owns_source = allocate;
assign write_dir = writing;
"""
    return cone("chooseHW", inputs, outputs, body)


def source(sv, depth):
    priority = one(r"^  (integer s;\s+always @\* begin.*?^  end)$", sv)
    # Localize the procedural loop counter, which has no reads elsewhere.
    priority = replace(
        priority, [("source =", "encode ="), ("always @* begin", "begin")]
    )
    inputs = {
        "reserved": depth,
        **bits("reset allocate a_open auto_buffer_out_d_valid"),
        "auto_buffer_out_a_bits_source": 4,
        "auto_buffer_out_d_bits_source": 4,
    }
    outputs = {"after": depth, "next_source": 4, **bits("consume available accepts")}
    tag = wire(sv, "tag")
    matched = wire(sv, "matched")
    reply = wire(sv, "reply")
    d = equation(sv, "auto_buffer_out_d_ready")
    reset = one(r"^      (reserved <= [^;]+;)", sv)
    take = one(r"^        (auto_buffer_out_a_bits_source <= [^;]+;)", sv)
    add = one(r"^        (reserved\[source\] <= [^;]+;)", sv)
    clear = one(r"^        (reserved\[tag\] <= [^;]+;)", sv)
    block = f"""if (reset) {reset}
  else begin
    if (allocate) begin
      {take}
      {add}
    end
    if (reply) {clear}
  end"""
    block = replace(
        block,
        [
            ("reserved", "after"),
            ("auto_buffer_out_a_bits_source", "next_source"),
            ("<=", "="),
        ],
    )
    body = f"""
localparam integer DEPTH = {depth};
localparam integer PTR = $clog2(DEPTH);
function automatic [PTR-1:0] encode(input [DEPTH-1:0] reserved);
{priority}
endfunction
wire [PTR-1:0] source = encode(reserved);
{tag}
{matched}
wire auto_buffer_out_d_ready = {d};
{reply}
always_comb begin
  after = reserved;
  next_source = auto_buffer_out_a_bits_source;
  {block}
end
assign consume = reply;
assign available = !(&reserved);
assign accepts = auto_buffer_out_d_ready;
"""
    return cone(f"source{depth}HW", inputs, outputs, body)


def bursts(sv):
    inputs = bits("writing push_r push_b pair_read w_last") | {
        "read_index": 8,
        "write_index": 8,
        "ar_len": 8,
        "aw_len": 8,
    }
    outputs = {"next_read": 8, "next_write": 8, **bits("end_ar end_aw end_w")}
    # Each burst length is a field of its queue head.
    one(
        r"^  (assign \{id, start, len, size, burst, locked\} = writing \? aw_head : ar_head;)",
        sv,
    )
    rd = one(
        r"^      (if \(push_r\) begin\n        if \(!writing\) read_index <= [^;]+;)",
        sv,
    )
    wr = one(r"^      (if \(push_b\) begin\n        write_index <= [^;]+;)", sv)
    body = f"""
wire [7:0] len = writing ? aw_len : ar_len;
{wire(sv, "index")}
{wire(sv, "last")}
wire pop_ar = {equation(sv, "pop_ar")};
wire pop_aw = {equation(sv, "pop_aw")};
wire pop_w = {equation(sv, "pop_w")};
assign end_ar = pop_ar;
assign end_aw = pop_aw;
assign end_w = pop_w;
always_comb begin
  next_read = read_index;
  next_write = write_index;
  {rd} end
  {wr} end
end
"""
    body = replace(
        body, [("read_index <=", "next_read ="), ("write_index <=", "next_write =")]
    )
    return cone("burstHW", inputs, outputs, body)


def queue(sv, depth):
    ptr = depth.bit_length() - 1
    inputs = {"rd": ptr, "wr": ptr, "count": ptr + 1, **bits("reset push pop")}
    outputs = {
        "next_rd": ptr,
        "next_wr": ptr,
        "next_count": ptr + 1,
        **bits("can_push can_pop"),
    }
    block = one(r"^  always @\(posedge clock\) (begin\n.*?^  end)$", sv)
    # The payload memory is independent of the cursor update.
    block = replace(
        block,
        [
            ("data[wr] <= payload;", ""),
            ("rd <=", "next_rd ="),
            ("wr <=", "next_wr ="),
            ("count <=", "next_count ="),
        ],
    )
    body = f"""
localparam integer PTR = {ptr};
assign can_push = {equation(sv, "space")};
assign can_pop = {equation(sv, "valid")};
always_comb begin
  next_rd = rd;
  next_wr = wr;
  next_count = count;
  {block}
end
"""
    return cone(f"queue{depth}HW", inputs, outputs, body)


def certificate(out):
    sv, fifo, _ = (out / "NativeAXI4TL.sv").read_text().split("endmodule")
    sv = re.sub(r"//[^\n]*", "", sv)
    if any(
        len(re.findall(rf"\b{k}(?:\[\w+\])?\s*<=", sv)) != expected
        for k, expected in (
            ("reserved", 3),
            ("prefer_write", 2),
            ("a_valid", 2),
            ("auto_buffer_out_a_bits_source", 1),
        )
    ):
        raise ValueError("unexpected bridge scheduler register writer")
    for pattern in (
        r"^  always @\(posedge clock\) begin\n    (if \(reset\) begin)",
        r"^      (if \(allocate\) begin)\s+atomic <=",
        r"^      (if \(reply\) begin)\s+reserved\[tag\] <=",
    ):
        one(pattern, sv)
    # Review all declarations used as cuts. The response queues, address
    # validation and command payload data paths have separate contracts.
    for declaration in (
        "localparam integer PTR = $clog2(DEPTH);",
        "reg [PTR:0] r_count, b_count;",
        "reg [DEPTH-1:0] reserved, is_write, upper, is_amo, is_exclusive;",
        "reg [PTR-1:0] source;",
        "reg a_valid, prefer_write;",
        "reg [7:0] read_index, write_index;",
        "output reg [3:0] auto_buffer_out_a_bits_source,",
        "input wire [3:0] auto_buffer_out_d_bits_source,",
    ):
        if sv.count(declaration) != 1:
            raise ValueError("unsupported AXI bridge scheduler declaration")
    for declaration in (
        "localparam integer PTR = $clog2(DEPTH);",
        "reg [PTR-1:0] rd, wr;",
        "reg [PTR:0] count;",
        "assign head = data[rd];",
    ):
        if fifo.count(declaration) != 1:
            raise ValueError("unsupported AXI bridge command queue")
    template = (FORMAL / "Bridge.lean.in").read_text()
    first, repeated = template.split("@depths@")
    code = first.replace("@choices@", arbitration(sv) + bursts(sv))
    for depth in (2, 4, 8, 16):
        code += (
            repeated.replace("@source@", source(sv, depth) + queue(fifo, depth))
            .replace("@depth@", str(depth))
            .replace("@ptr@", str(depth.bit_length() - 1))
            .replace("@width@", str(depth.bit_length()))
        )
    return code + "\nend NativeSystem.BridgeRTL\n"
