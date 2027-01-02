import BoomFabricSourceLink
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- Specialized two-state semantics of the DEPTH=8 NativeMemory AXI master.
   Guarded assignments use the old register bank and commit in source order.
   Ascending unpacked slot arrays have element zero at the MSB, while the
   one-bit vectors use descending packed indices. -/
namespace BoomBus
open CIRCTSSA
open BoomSRAM (Bytes join)
set_option maxHeartbeats 25000000
set_option maxRecDepth 30000

run_cmd BoomFabricSource.capture `BoomBus.native "hw.NativeMemory.sv"
run_cmd BoomFabricSource.capture `BoomBus.reference "firrtl.NativeMemory.sv"

def sub (w x y : Nat) := if x < y then 2^w + x - y else x-y
def neg (x : Nat) := sub 8 0 x
def low (x : Nat) := x &&& neg x
def take (x i : Nat) := slice (if i < 8 then x / 2^i else 0) 0 1
def shift (x i : Nat) := if i < 8 then (x * 2^i) % 2^8 else 0
def put (x i b : Nat) := (x &&& (shift 1 i ^^^ 255)) ||| shift b i
def get (w x i : Nat) :=
  let pos := sub 3 7 i * w
  if pos < 8*w then slice x pos w else 0
def set (w x i b : Nat) :=
  let pos := sub 3 7 i * w
  if pos < 8*w then x ^^^ ((slice x pos w ^^^ b) * 2^pos) else x
def indexOf (x : Nat) :=
  let step := fun i prev => if slice x i 1 = 0 then prev else i
  step 7 (step 6 (step 5 (step 4 (step 3 (step 2 (slice x 1 1))))))
def ptr (h : Nat) := slice h 0 3
def inc (x : Nat) := (x + 1) % 16
def selectHalf (second : Bool) (x w : Nat) :=
  if second then slice x w w else slice x 0 w

-- Every variable on the right of an assignment is selected through this
-- typed operand vocabulary. Rendering and sampling share the same selectors.
inductive Pin where
  | addr_sent | ar_head | aw_head | data_sent | done
  | failed | fault_q | held | high_data | live
  | low_data | mask | payload | priority_mask | read_tail
  | reads | second | sector | tag | upper
  | w_head | write_tail | writes | writing | reset
  | io_valid | io_address | io_wdata | io_wmask | io_tag
  | io_resp_ready | io_ar_ready | io_aw_ready | io_b_bits_id | io_b_bits_resp
  | io_b_valid | io_r_bits_data | io_r_bits_id | io_r_bits_last | io_r_bits_resp
  | io_r_valid | io_w_ready

def Pin.text : Pin → Bytes
  | .addr_sent => "addr_sent"
  | .ar_head => "ar_head"
  | .aw_head => "aw_head"
  | .data_sent => "data_sent"
  | .done => "done"
  | .failed => "failed"
  | .fault_q => "fault_q"
  | .held => "held"
  | .high_data => "high_data"
  | .live => "live"
  | .low_data => "low_data"
  | .mask => "mask"
  | .payload => "payload"
  | .priority_mask => "priority_mask"
  | .read_tail => "read_tail"
  | .reads => "reads"
  | .second => "second"
  | .sector => "sector"
  | .tag => "tag"
  | .upper => "upper"
  | .w_head => "w_head"
  | .write_tail => "write_tail"
  | .writes => "writes"
  | .writing => "writing"
  | .reset => "reset"
  | .io_valid => "io_valid"
  | .io_address => "io_address"
  | .io_wdata => "io_wdata"
  | .io_wmask => "io_wmask"
  | .io_tag => "io_tag"
  | .io_resp_ready => "io_resp_ready"
  | .io_ar_ready => "io_ar_ready"
  | .io_aw_ready => "io_aw_ready"
  | .io_b_bits_id => "io_b_bits_id"
  | .io_b_bits_resp => "io_b_bits_resp"
  | .io_b_valid => "io_b_valid"
  | .io_r_bits_data => "io_r_bits_data"
  | .io_r_bits_id => "io_r_bits_id"
  | .io_r_bits_last => "io_r_bits_last"
  | .io_r_bits_resp => "io_r_bits_resp"
  | .io_r_valid => "io_r_valid"
  | .io_w_ready => "io_w_ready"

abbrev Env := Pin → Nat
abbrev Wiring := Pin → Pin
def direct : Wiring := id
def render (w : Wiring) : Bytes :=
  let p := fun i => Pin.text (w i)
  join [
    ("// Split-phase 128-bit sectors to AXI4 INCR bursts of two 64-bit beats.\n" : Bytes),
    ("// DEPTH is 2, 4, 8 or 16. The manager orders conflicting line accesses.\n" : Bytes),
    ("// Each accepted sector owns an AXI ID and its entire response buffer\n" : Bytes),
    ("// until the manager accepts the tagged completion.\n" : Bytes),
    ("module NativeMemory #(\n" : Bytes),
    ("  parameter integer DEPTH = 8\n" : Bytes),
    (") (\n" : Bytes),
    ("  input wire clock,\n" : Bytes),
    ("  input wire reset,\n" : Bytes),
    ("  input wire io_valid,\n" : Bytes),
    ("  output wire io_ready,\n" : Bytes),
    ("  input wire [31:0] io_address,\n" : Bytes),
    ("  input wire [127:0] io_wdata,\n" : Bytes),
    ("  input wire [15:0] io_wmask,\n" : Bytes),
    ("  input wire [3:0] io_tag,\n" : Bytes),
    ("  output wire io_resp_valid,\n" : Bytes),
    ("  input wire io_resp_ready,\n" : Bytes),
    ("  output wire [3:0] io_resp_tag,\n" : Bytes),
    ("  output wire [127:0] io_resp_data,\n" : Bytes),
    ("  output wire io_resp_error,\n" : Bytes),
    ("  output wire fault,\n" : Bytes),
    ("\n" : Bytes),
    ("  input wire io_aw_ready,\n" : Bytes),
    ("  output wire io_aw_valid,\n" : Bytes),
    ("  output wire [31:0] io_aw_bits_addr,\n" : Bytes),
    ("  output wire [3:0] io_aw_bits_id,\n" : Bytes),
    ("  input wire io_w_ready,\n" : Bytes),
    ("  output wire io_w_valid,\n" : Bytes),
    ("  output wire [63:0] io_w_bits_data,\n" : Bytes),
    ("  output wire [7:0] io_w_bits_strb,\n" : Bytes),
    ("  output wire io_w_bits_last,\n" : Bytes),
    ("  output wire io_b_ready,\n" : Bytes),
    ("  input wire io_b_valid,\n" : Bytes),
    ("  input wire [3:0] io_b_bits_id,\n" : Bytes),
    ("  input wire [1:0] io_b_bits_resp,\n" : Bytes),
    ("  input wire io_ar_ready,\n" : Bytes),
    ("  output wire io_ar_valid,\n" : Bytes),
    ("  output wire [31:0] io_ar_bits_addr,\n" : Bytes),
    ("  output wire [3:0] io_ar_bits_id,\n" : Bytes),
    ("  output wire io_r_ready,\n" : Bytes),
    ("  input wire io_r_valid,\n" : Bytes),
    ("  input wire [3:0] io_r_bits_id,\n" : Bytes),
    ("  input wire [63:0] io_r_bits_data,\n" : Bytes),
    ("  input wire [1:0] io_r_bits_resp,\n" : Bytes),
    ("  input wire io_r_bits_last\n" : Bytes),
    (");\n" : Bytes),
    ("  localparam integer PTR = $clog2(DEPTH);\n" : Bytes),
    ("  function automatic [PTR-1:0] index_of(input [DEPTH-1:0] onehot);\n" : Bytes),
    ("    integer i;\n" : Bytes),
    ("    begin\n" : Bytes),
    ("      index_of = '0;\n" : Bytes),
    ("      for (i = 0; i < DEPTH; i = i + 1)\n" : Bytes),
    ("        if (onehot[i]) index_of = PTR'(i);\n" : Bytes),
    ("    end\n" : Bytes),
    ("  endfunction\n" : Bytes),
    ("\n" : Bytes),
    ("  reg [DEPTH-1:0] live, writing, addr_sent, data_sent, upper, done, failed;\n" : Bytes),
    ("  reg [3:0] tag [0:DEPTH-1];\n" : Bytes),
    ("  reg [27:0] sector [0:DEPTH-1];\n" : Bytes),
    ("  reg [15:0] mask [0:DEPTH-1];\n" : Bytes),
    ("  reg [127:0] payload [0:DEPTH-1];\n" : Bytes),
    ("  reg [63:0] low_data [0:DEPTH-1], high_data [0:DEPTH-1];\n" : Bytes),
    ("\n" : Bytes),
    ("  wire [DEPTH-1:0] available = ~" : Bytes), p .live, (";\n" : Bytes),
    ("  wire [PTR-1:0] slot = index_of(available & -available);\n" : Bytes),
    ("  assign io_ready = !" : Bytes), p .reset, (" && |available;\n" : Bytes),
    ("  wire push = " : Bytes), p .io_valid, (" && io_ready;\n" : Bytes),
    ("\n" : Bytes),
    ("  // Push one ID into the appropriate ring. The wrap bit distinguishes\n" : Bytes),
    ("  // full and empty. Both AW and W traverse the write ring in FIFO order,\n" : Bytes),
    ("  // independently, so W can precede AW and an entire burst stays together.\n" : Bytes),
    ("  reg [PTR-1:0] reads [0:DEPTH-1], writes [0:DEPTH-1];\n" : Bytes),
    ("  reg [PTR:0] read_tail, write_tail, ar_head, aw_head, w_head;\n" : Bytes),
    ("  reg second;\n" : Bytes),
    ("  reg fault_q;\n" : Bytes),
    ("  assign fault = !" : Bytes), p .reset, (" && " : Bytes), p .fault_q, (";\n" : Bytes),
    ("  wire [PTR-1:0] ar = " : Bytes), p .reads, ("[" : Bytes), p .ar_head, ("[PTR-1:0]];\n" : Bytes),
    ("  wire [PTR-1:0] aw = " : Bytes), p .writes, ("[" : Bytes), p .aw_head, ("[PTR-1:0]];\n" : Bytes),
    ("  wire [PTR-1:0] w = " : Bytes), p .writes, ("[" : Bytes), p .w_head, ("[PTR-1:0]];\n" : Bytes),
    ("  assign io_ar_valid = !" : Bytes), p .reset, (" && " : Bytes), p .ar_head, (" != " : Bytes), p .read_tail, (";\n" : Bytes),
    ("  assign io_ar_bits_addr = " : Bytes), p .reset, (" ? '0 : ({" : Bytes), p .sector, ("[ar], 4'b0});\n" : Bytes),
    ("  assign io_ar_bits_id = " : Bytes), p .reset, (" ? '0 : (4'(ar));\n" : Bytes),
    ("  assign io_aw_valid = !" : Bytes), p .reset, (" && " : Bytes), p .aw_head, (" != " : Bytes), p .write_tail, (";\n" : Bytes),
    ("  assign io_aw_bits_addr = " : Bytes), p .reset, (" ? '0 : ({" : Bytes), p .sector, ("[aw], 4'b0});\n" : Bytes),
    ("  assign io_aw_bits_id = " : Bytes), p .reset, (" ? '0 : (4'(aw));\n" : Bytes),
    ("  assign io_w_valid = !" : Bytes), p .reset, (" && " : Bytes), p .w_head, (" != " : Bytes), p .write_tail, (";\n" : Bytes),
    ("  assign io_w_bits_data = " : Bytes), p .reset, (" ? '0 : (" : Bytes), p .second, (" ? " : Bytes), p .payload, ("[w][127:64] : " : Bytes), p .payload, ("[w][63:0]);\n" : Bytes),
    ("  assign io_w_bits_strb = " : Bytes), p .reset, (" ? '0 : (" : Bytes), p .second, (" ? " : Bytes), p .mask, ("[w][15:8] : " : Bytes), p .mask, ("[w][7:0]);\n" : Bytes),
    ("  assign io_w_bits_last = " : Bytes), p .reset, (" ? '0 : (" : Bytes), p .second, (");\n" : Bytes),
    ("\n" : Bytes),
    ("  // R and B may complete different requests together. Read assembly and\n" : Bytes),
    ("  // error state are per ID, allowing arbitrary interleaving between IDs.\n" : Bytes),
    ("  assign io_r_ready = !" : Bytes), p .reset, (";\n" : Bytes),
    ("  assign io_b_ready = !" : Bytes), p .reset, (";\n" : Bytes),
    ("  wire [PTR-1:0] r = " : Bytes), p .io_r_bits_id, ("[PTR-1:0];\n" : Bytes),
    ("  wire [PTR-1:0] b = " : Bytes), p .io_b_bits_id, ("[PTR-1:0];\n" : Bytes),
    ("  wire match_r = " : Bytes), p .io_r_bits_id, (" == 4'(r) && " : Bytes), p .live, ("[r] && !" : Bytes), p .writing, ("[r] && " : Bytes), p .addr_sent, ("[r] && !" : Bytes), p .done, ("[r];\n" : Bytes),
    ("  wire match_b = " : Bytes), p .io_b_bits_id, (" == 4'(b) && " : Bytes), p .live, ("[b] && " : Bytes), p .writing, ("[b] && " : Bytes), p .addr_sent, ("[b] && " : Bytes), p .data_sent, ("[b] && !" : Bytes), p .done, ("[b];\n" : Bytes),
    ("\n" : Bytes),
    ("  // Round-robin among completed IDs. Once a response is presented, later\n" : Bytes),
    ("  // AXI completions cannot displace it while the manager is stalled.\n" : Bytes),
    ("  reg [DEPTH-1:0] priority_mask, held;\n" : Bytes),
    ("  wire [DEPTH-1:0] eligible = " : Bytes), p .done, (" & " : Bytes), p .priority_mask, (";\n" : Bytes),
    ("  wire [DEPTH-1:0] candidates = |eligible ? eligible : " : Bytes), p .done, (";\n" : Bytes),
    ("  wire [DEPTH-1:0] winner = |" : Bytes), p .held, (" ? " : Bytes), p .held, (" : candidates & -candidates;\n" : Bytes),
    ("  wire [PTR-1:0] ret = index_of(winner);\n" : Bytes),
    ("  assign io_resp_valid = !" : Bytes), p .reset, (" && |" : Bytes), p .done, (";\n" : Bytes),
    ("  assign io_resp_tag = " : Bytes), p .tag, ("[ret];\n" : Bytes),
    ("  assign io_resp_error = " : Bytes), p .failed, ("[ret];\n" : Bytes),
    ("  assign io_resp_data = (" : Bytes), p .writing, ("[ret] || " : Bytes), p .failed, ("[ret]) ? 128'b0 : {" : Bytes), p .high_data, ("[ret], " : Bytes), p .low_data, ("[ret]};\n" : Bytes),
    ("\n" : Bytes),
    ("  always @(posedge clock) begin\n" : Bytes),
    ("    if (" : Bytes), p .reset, (") begin\n" : Bytes),
    ("      " : Bytes), p .fault_q, (" <= 0;\n" : Bytes),
    ("      " : Bytes), p .writing, (" <= '0;\n" : Bytes),
    ("      " : Bytes), p .addr_sent, (" <= '0;\n" : Bytes),
    ("      " : Bytes), p .data_sent, (" <= '0;\n" : Bytes),
    ("      " : Bytes), p .upper, (" <= '0;\n" : Bytes),
    ("      " : Bytes), p .failed, (" <= '0;\n" : Bytes),
    ("      " : Bytes), p .tag, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .sector, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .mask, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .payload, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .low_data, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .high_data, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .reads, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .writes, (" <= '{default:'0};\n" : Bytes),
    ("      " : Bytes), p .live, (" <= '0;\n" : Bytes),
    ("      " : Bytes), p .done, (" <= '0;\n" : Bytes),
    ("      " : Bytes), p .read_tail, (" <= 0;\n" : Bytes),
    ("      " : Bytes), p .write_tail, (" <= 0;\n" : Bytes),
    ("      " : Bytes), p .ar_head, (" <= 0;\n" : Bytes),
    ("      " : Bytes), p .aw_head, (" <= 0;\n" : Bytes),
    ("      " : Bytes), p .w_head, (" <= 0;\n" : Bytes),
    ("      " : Bytes), p .second, (" <= 0;\n" : Bytes),
    ("      " : Bytes), p .priority_mask, (" <= '1;\n" : Bytes),
    ("      " : Bytes), p .held, (" <= '0;\n" : Bytes),
    ("    end else begin\n" : Bytes),
    ("      if (push) begin\n" : Bytes),
    ("        " : Bytes), p .live, ("[slot] <= 1;\n" : Bytes),
    ("        " : Bytes), p .writing, ("[slot] <= |" : Bytes), p .io_wmask, (";\n" : Bytes),
    ("        " : Bytes), p .addr_sent, ("[slot] <= 0;\n" : Bytes),
    ("        " : Bytes), p .data_sent, ("[slot] <= 0;\n" : Bytes),
    ("        " : Bytes), p .upper, ("[slot] <= 0;\n" : Bytes),
    ("        " : Bytes), p .failed, ("[slot] <= 0;\n" : Bytes),
    ("        " : Bytes), p .tag, ("[slot] <= " : Bytes), p .io_tag, (";\n" : Bytes),
    ("        " : Bytes), p .sector, ("[slot] <= " : Bytes), p .io_address, ("[31:4];\n" : Bytes),
    ("        if (|" : Bytes), p .io_wmask, (") begin\n" : Bytes),
    ("          " : Bytes), p .mask, ("[slot] <= " : Bytes), p .io_wmask, (";\n" : Bytes),
    ("          " : Bytes), p .payload, ("[slot] <= " : Bytes), p .io_wdata, (";\n" : Bytes),
    ("          " : Bytes), p .writes, ("[" : Bytes), p .write_tail, ("[PTR-1:0]] <= slot;\n" : Bytes),
    ("          " : Bytes), p .write_tail, (" <= " : Bytes), p .write_tail, (" + 1'b1;\n" : Bytes),
    ("        end else begin\n" : Bytes),
    ("          " : Bytes), p .reads, ("[" : Bytes), p .read_tail, ("[PTR-1:0]] <= slot;\n" : Bytes),
    ("          " : Bytes), p .read_tail, (" <= " : Bytes), p .read_tail, (" + 1'b1;\n" : Bytes),
    ("        end\n" : Bytes),
    ("      end\n" : Bytes),
    ("      if (io_ar_valid && " : Bytes), p .io_ar_ready, (") begin\n" : Bytes),
    ("        " : Bytes), p .addr_sent, ("[ar] <= 1;\n" : Bytes),
    ("        " : Bytes), p .ar_head, (" <= " : Bytes), p .ar_head, (" + 1'b1;\n" : Bytes),
    ("      end\n" : Bytes),
    ("      if (io_aw_valid && " : Bytes), p .io_aw_ready, (") begin\n" : Bytes),
    ("        " : Bytes), p .addr_sent, ("[aw] <= 1;\n" : Bytes),
    ("        " : Bytes), p .aw_head, (" <= " : Bytes), p .aw_head, (" + 1'b1;\n" : Bytes),
    ("      end\n" : Bytes),
    ("      if (io_w_valid && " : Bytes), p .io_w_ready, (") begin\n" : Bytes),
    ("        " : Bytes), p .second, (" <= !" : Bytes), p .second, (";\n" : Bytes),
    ("        if (" : Bytes), p .second, (") begin\n" : Bytes),
    ("          " : Bytes), p .data_sent, ("[w] <= 1;\n" : Bytes),
    ("          " : Bytes), p .w_head, (" <= " : Bytes), p .w_head, (" + 1'b1;\n" : Bytes),
    ("        end\n" : Bytes),
    ("      end\n" : Bytes),
    ("      if (" : Bytes), p .io_r_valid, (") begin\n" : Bytes),
    ("        if (!match_r) " : Bytes), p .fault_q, (" <= 1;\n" : Bytes),
    ("        else begin\n" : Bytes),
    ("          if (!" : Bytes), p .upper, ("[r]) " : Bytes), p .low_data, ("[r] <= " : Bytes), p .io_r_bits_data, (";\n" : Bytes),
    ("          else " : Bytes), p .high_data, ("[r] <= " : Bytes), p .io_r_bits_data, (";\n" : Bytes),
    ("          " : Bytes), p .upper, ("[r] <= 1;\n" : Bytes),
    ("          // Drain malformed long bursts through RLAST before freeing the ID.\n" : Bytes),
    ("          if (" : Bytes), p .io_r_bits_last, (" != " : Bytes), p .upper, ("[r]) " : Bytes), p .fault_q, (" <= 1;\n" : Bytes),
    ("          if (" : Bytes), p .io_r_bits_resp, ("[1] || " : Bytes), p .io_r_bits_last, (" != " : Bytes), p .upper, ("[r]) " : Bytes), p .failed, ("[r] <= 1;\n" : Bytes),
    ("          if (" : Bytes), p .io_r_bits_last, (") " : Bytes), p .done, ("[r] <= 1;\n" : Bytes),
    ("        end\n" : Bytes),
    ("      end\n" : Bytes),
    ("      if (" : Bytes), p .io_b_valid, (") begin\n" : Bytes),
    ("        if (!match_b) " : Bytes), p .fault_q, (" <= 1;\n" : Bytes),
    ("        else begin\n" : Bytes),
    ("          " : Bytes), p .failed, ("[b] <= " : Bytes), p .io_b_bits_resp, ("[1];\n" : Bytes),
    ("          " : Bytes), p .done, ("[b] <= 1;\n" : Bytes),
    ("        end\n" : Bytes),
    ("      end\n" : Bytes),
    ("      if (io_resp_valid) begin\n" : Bytes),
    ("        if (!" : Bytes), p .io_resp_ready, (") " : Bytes), p .held, (" <= winner;\n" : Bytes),
    ("        else begin\n" : Bytes),
    ("          " : Bytes), p .held, (" <= '0;\n" : Bytes),
    ("          " : Bytes), p .priority_mask, (" <= ~(winner | (winner - 1'b1));\n" : Bytes),
    ("          " : Bytes), p .live, ("[ret] <= 0;\n" : Bytes),
    ("          " : Bytes), p .done, ("[ret] <= 0;\n" : Bytes),
    ("        end\n" : Bytes),
    ("      end\n" : Bytes),
    ("    end\n" : Bytes),
    ("  end\n" : Bytes),
    ("endmodule\n" : Bytes)]

theorem hwBytes : native = render direct := by decide +kernel
theorem refBytes : reference = render direct := by decide +kernel

structure Registers where
  addr_sent : Nat
  ar_head : Nat
  aw_head : Nat
  data_sent : Nat
  done : Nat
  failed : Nat
  fault_q : Nat
  held : Nat
  high_data : Nat
  live : Nat
  low_data : Nat
  mask : Nat
  payload : Nat
  priority_mask : Nat
  read_tail : Nat
  reads : Nat
  second : Nat
  sector : Nat
  tag : Nat
  upper : Nat
  w_head : Nat
  write_tail : Nat
  writes : Nat
  writing : Nat

structure Outputs where
  io_ready : Nat
  io_resp_valid : Nat
  io_resp_tag : Nat
  io_resp_data : Nat
  io_resp_error : Nat
  fault : Nat
  io_ar_bits_addr : Nat
  io_ar_bits_id : Nat
  io_ar_valid : Nat
  io_aw_bits_addr : Nat
  io_aw_bits_id : Nat
  io_aw_valid : Nat
  io_b_ready : Nat
  io_r_ready : Nat
  io_w_bits_data : Nat
  io_w_bits_last : Nat
  io_w_bits_strb : Nat
  io_w_valid : Nat

-- The index decoder takes the highest set bit, even on power-up inputs
-- with multiple winners. Rings are selected with the low three bits.
def rst (p : Env) := p .reset != 0
def available (p : Env) := p .live ^^^ 255
def ready (p : Env) := !rst p && (available p != 0)
def push (p : Env) := (p .io_valid != 0) && ready p
def write (p : Env) := p .io_wmask != 0
def slot (p : Env) := indexOf (low (available p))
def ar (p : Env) := get 3 (p .reads) (ptr (p .ar_head))
def aw (p : Env) := get 3 (p .writes) (ptr (p .aw_head))
def wr (p : Env) := get 3 (p .writes) (ptr (p .w_head))
def second (p : Env) := p .second != 0
def arValid (p : Env) := !rst p && (p .ar_head != p .read_tail)
def awValid (p : Env) := !rst p && (p .aw_head != p .write_tail)
def wValid (p : Env) := !rst p && (p .w_head != p .write_tail)
def arFire (p : Env) := arValid p && (p .io_ar_ready != 0)
def awFire (p : Env) := awValid p && (p .io_aw_ready != 0)
def wFire (p : Env) := wValid p && (p .io_w_ready != 0)
def r (p : Env) := ptr (p .io_r_bits_id)
def b (p : Env) := ptr (p .io_b_bits_id)
def atBit (x i : Nat) := take x i != 0
def matchR (p : Env) := (p .io_r_bits_id == r p) && atBit (p .live) (r p) &&
  !atBit (p .writing) (r p) && atBit (p .addr_sent) (r p) && !atBit (p .done) (r p)
def matchB (p : Env) := (p .io_b_bits_id == b p) && atBit (p .live) (b p) &&
  atBit (p .writing) (b p) && atBit (p .addr_sent) (b p) &&
  atBit (p .data_sent) (b p) && !atBit (p .done) (b p)
def rBeat (p : Env) := matchR p && (p .io_r_valid != 0)
def bBeat (p : Env) := matchB p && (p .io_b_valid != 0)
def upper (p : Env) := atBit (p .upper) (r p)
def malformed (p : Env) := p .io_r_bits_last != take (p .upper) (r p)
def bad (p : Env) := (slice (p .io_r_bits_resp) 1 1 != 0) || malformed p
def last (p : Env) := p .io_r_bits_last != 0
def winner (p : Env) :=
  let eligible := p .done &&& p .priority_mask
  let candidates := if eligible != 0 then eligible else p .done
  if p .held != 0 then p .held else low candidates
def ret (p : Env) := indexOf (winner p)
def respValid (p : Env) := !rst p && (p .done != 0)
def respReady (p : Env) := p .io_resp_ready != 0
def pop (p : Env) := respValid p && respReady p
def outputs (p : Env) : Outputs :=
  let returning := ret p
  let error := take (p .failed) returning
  let zero := fun n => if rst p then 0 else n
  { io_ready := (ready p).toNat
    io_resp_valid := (respValid p).toNat
    io_resp_error := error
    io_resp_tag := get 4 (p .tag) returning
    io_resp_data := if atBit (p .writing) returning || (error != 0) then 0 else
      (get 64 (p .high_data) returning * 2^64) ||| get 64 (p .low_data) returning
    fault := (!rst p && (p .fault_q != 0)).toNat
    io_ar_bits_addr := zero (get 28 (p .sector) (ar p) * 16)
    io_ar_bits_id := zero (ar p)
    io_ar_valid := (arValid p).toNat
    io_aw_bits_addr := zero (get 28 (p .sector) (aw p) * 16)
    io_aw_bits_id := zero (aw p)
    io_aw_valid := (awValid p).toNat
    io_b_ready := (!rst p).toNat
    io_r_ready := (!rst p).toNat
    io_w_bits_data := zero (selectHalf (second p) (get 128 (p .payload) (wr p)) 64)
    io_w_bits_last := (!rst p && second p).toNat
    io_w_bits_strb := zero (selectHalf (second p) (get 16 (p .mask) (wr p)) 8)
    io_w_valid := (wValid p).toNat }

-- Dynamic writes layer in procedural order. Distinct events can name
-- the same ID in arbitrary initial states. No exclusivity assumption.
def assignBit (old : Nat) (fire : Bool) (idx val : Nat) :=
  if fire then put old idx val else old
def next (p : Env) : Registers :=
  let initial := fun k => assignBit (p k) (push p) (slot p) 0
  let readPush := !write p && push p
  let writePush := write p && push p
  let wLast := second p && wFire p
  let zero := fun n => if rst p then 0 else n
  let atSlot := fun w k data en => zero (if en = true then set w (p k) (slot p) data else p k)
  let addr := assignBit (initial .addr_sent) (arFire p) (ar p) 1
  let done := assignBit (p .done) (last p && rBeat p) (r p) 1
  let done := assignBit done (bBeat p) (b p) 1
  let failed := assignBit (initial .failed) (rBeat p && bad p) (r p) 1
  let fault := ((p .io_b_valid != 0) && !matchB p) ||
      ((p .io_r_valid != 0) && (!matchR p || malformed p))
  let occupied := assignBit (p .live) (push p) (slot p) 1
  { addr_sent := zero (assignBit addr (awFire p) (aw p) 1)
    ar_head := zero (if arFire p then inc (p .ar_head) else p .ar_head)
    aw_head := zero (if awFire p then inc (p .aw_head) else p .aw_head)
    data_sent := zero (assignBit (initial .data_sent) wLast (wr p) 1)
    done := zero (assignBit done (pop p) (ret p) 0)
    failed := zero (assignBit failed (bBeat p) (b p) (slice (p .io_b_bits_resp) 1 1))
    fault_q := zero (if fault then 1 else p .fault_q)
    held := zero (if respValid p then (if respReady p then 0 else winner p) else p .held)
    high_data := zero (if rBeat p && upper p then set 64 (p .high_data) (r p) (p .io_r_bits_data)
                       else p .high_data)
    live := zero (assignBit occupied (pop p) (ret p) 0)
    low_data := zero (if rBeat p && !upper p then set 64 (p .low_data) (r p) (p .io_r_bits_data)
                      else p .low_data)
    mask := atSlot 16 .mask (p .io_wmask) writePush
    payload := atSlot 128 .payload (p .io_wdata) writePush
    priority_mask := if rst p then 255 else
      if pop p then (winner p ||| ((winner p + 255) % 256)) ^^^ 255 else p .priority_mask
    read_tail := zero (if readPush then inc (p .read_tail) else p .read_tail)
    reads := zero (if readPush then set 3 (p .reads) (ptr (p .read_tail)) (slot p) else p .reads)
    second := zero (if wFire p then (!second p).toNat else p .second)
    sector := atSlot 28 .sector (slice (p .io_address) 4 28) (push p)
    tag := atSlot 4 .tag (p .io_tag) (push p)
    upper := zero (assignBit (initial .upper) (rBeat p) (r p) 1)
    w_head := zero (if wLast then inc (p .w_head) else p .w_head)
    write_tail := zero (if writePush then inc (p .write_tail) else p .write_tail)
    writes := zero (if writePush then set 3 (p .writes) (ptr (p .write_tail)) (slot p) else p .writes)
    writing := zero (assignBit (p .writing) (push p) (slot p) (write p).toNat) }

def execute (src : Bytes) (p : Env) :=
  if src = render direct then some (outputs (p ∘ direct), next (p ∘ direct)) else none

end BoomBus
