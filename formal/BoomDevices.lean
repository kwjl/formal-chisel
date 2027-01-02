import BoomDevicesGates
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init
namespace BoomDevices
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open BoomSRAM (Bytes join)
set_option maxHeartbeats 32000000
set_option maxRecDepth 28000

run_cmd BoomFabricSource.capture `BoomDevices.native "hw.NativeDevices.sv"
run_cmd BoomFabricSource.capture `BoomDevices.reference "firrtl.NativeDevices.sv"
run_cmd BoomFabricSource.capture `BoomDevices.hwPlatform "hw.NativePlatform.sv"
run_cmd BoomFabricSource.capture `BoomDevices.refPlatform "firrtl.NativePlatform.sv"

-- Fixed two-state template. The roles of the sampled signals are shared
-- by the rendering and by the writer semantics below.
inductive Signal where
  | reset | valid | address | wmask | wdata | external_irq

def Signal.name : Signal → String
  | .reset => "reset" | .valid => "valid" | .address => "address"
  | .wmask => "wmask" | .wdata => "wdata" | .external_irq => "external_irq"

def direct : Signal → Signal := id
-- Literal fragments are packed by the same byte convention as capture.
-- All comparisons involving the roles still reduce inside the kernel.
open Lean Elab Term in
elab "deviceBytes " s:str : term => do
  let data := s.getString.toUTF8.data
  return mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit data.size)
    (mkRawNatLit (data.foldr (fun c n => c.toNat + n * 256) 0))

def render (r : Signal → Signal) : Bytes :=
  let wire := fun i => Bytes.str (r i).name
  join [
    (deviceBytes r###"// CLINT and a single-source PLIC. One 128-bit beat per MMIO transaction.
// The byte "###),
    wire .address,
    (deviceBytes r###" selects side effects. Read data and strobes use bus lanes.
module NativeDevices #(
  parameter integer N = 1,
  parameter integer SUPERVISOR = 0,
  parameter [N-1:0] SUPERVISOR_MASK = {N{SUPERVISOR != 0}}
)(
  input wire clock, "###),
    wire .reset,
    (deviceBytes r###", "###),
    wire .external_irq,
    (deviceBytes r###",
  output wire [N-1:0] msip, mtip, meip, seip,
  input wire "###),
    wire .valid,
    (deviceBytes r###",
  input wire [31:0] "###),
    wire .address,
    (deviceBytes r###",
  input wire [127:0] "###),
    wire .wdata,
    (deviceBytes r###",
  input wire [15:0] "###),
    wire .wmask,
    (deviceBytes r###",
  output reg [127:0] rdata,
  output wire error
);
  // Match the PLIC interrupts-extended list in the device tree. Each
  // hart contributes a machine context and optionally a supervisor context.
  function automatic integer contexts_before(input integer count);
    integer k;
    begin
      contexts_before = count;
      for (k=0; k<count; k=k+1)
        if (SUPERVISOR_MASK[k]) contexts_before = contexts_before + 1;
    end
  endfunction
  localparam integer C = contexts_before(N);
  wire [31:0] base = {"###),
    wire .address,
    (deviceBytes r###"[31:4], 4'b0};
  wire write = "###),
    wire .valid,
    (deviceBytes r###" && |"###),
    wire .wmask,
    (deviceBytes r###";
  wire read = "###),
    wire .valid,
    (deviceBytes r###" && !write;
  wire clint = "###),
    wire .address,
    (deviceBytes r###"[31:16] == 16'h0200;
  wire plic = "###),
    wire .address,
    (deviceBytes r###"[31:26] == 6'h03;
  assign error = "###),
    wire .valid,
    (deviceBytes r###" && !(clint || plic);

  reg [N-1:0] software_irq;
  reg [63:0] mtime, compare_time [0:N-1];
  reg [C-1:0] enabled;
  reg [2:0] threshold [0:C-1];
  reg [2:0] irq_priority;
  reg pending, in_service;
  wire [C-1:0] claim, complete, interrupt_out;
  wire [127:0] byte_mask;
  genvar b, h, c;
  generate
    for (b=0; b<16; b=b+1)
      assign byte_mask[b*8+:8] = {8{"###),
    wire .wmask,
    (deviceBytes r###"[b]}};
    for (h=0; h<N; h=h+1) begin : hart
      localparam integer lane = 8*(h%2);
      localparam integer word = 4*(h%4);
      localparam integer machine = contexts_before(h);
      assign msip[h] = software_irq[h];
      assign mtip[h] = mtime >= compare_time[h];
      assign meip[h] = interrupt_out[machine];
      if (SUPERVISOR_MASK[h])
        assign seip[h] = interrupt_out[machine+1];
      else
        assign seip[h] = 1'b0;
      reg irq_q;
      assign software_irq[h] = irq_q;
      reg [63:0] compare_q;
      assign compare_time[h] = compare_q;
      always @(posedge clock) begin
        if ("###),
    wire .reset,
    (deviceBytes r###") begin
          irq_q <= 0;
          compare_q <= ~64'd0;
        end else begin
          if (write && base == 32'h02000000 + 16*(h/4) && "###),
    wire .wmask,
    (deviceBytes r###"[word])
            irq_q <= "###),
    wire .wdata,
    (deviceBytes r###"[8*word];
          if (write && base == 32'h02004000 + 16*(h/2))
            compare_q <= (compare_q & ~byte_mask[8*lane+:64]) |
                               ("###),
    wire .wdata,
    (deviceBytes r###"[8*lane+:64] & byte_mask[8*lane+:64]);
        end
      end
    end
    for (c=0; c<C; c=c+1) begin : context_registers
      localparam [31:0] context_base = 32'h0c200000 + 4096*c;
      assign interrupt_out[c] = pending && enabled[c] && irq_priority > threshold[c];
      // Claim uses enabled priorities independently of the interrupt threshold.
      assign claim[c] = read && "###),
    wire .address,
    (deviceBytes r###" == context_base + 4 &&
                        pending && enabled[c] && |irq_priority;
      // Unstrobed bytes of a partial write carry arbitrary data.
      assign complete[c] = write && base == context_base && "###),
    wire .wmask,
    (deviceBytes r###"[4] &&
                           ("###),
    wire .wdata,
    (deviceBytes r###"[63:32] & byte_mask[63:32]) == 32'd1 && enabled[c];
      reg enable_q;
      assign enabled[c] = enable_q;
      reg [2:0] threshold_q;
      assign threshold[c] = threshold_q;
      always @(posedge clock) begin
        if ("###),
    wire .reset,
    (deviceBytes r###") begin
          enable_q <= 0;
          threshold_q <= 0;
        end else if (write && "###),
    wire .wmask,
    (deviceBytes r###"[0]) begin
          if (base == 32'h0c002000 + 128*c) enable_q <= "###),
    wire .wdata,
    (deviceBytes r###"[1];
          if (base == context_base) threshold_q <= "###),
    wire .wdata,
    (deviceBytes r###"[2:0];
        end
      end
    end
  endgenerate

  always @(posedge clock) begin
    if ("###),
    wire .reset,
    (deviceBytes r###") begin
      mtime <= 0;
      irq_priority <= 0;
      pending <= 0;
      in_service <= 0;
    end else begin
      if (write && base == 32'h0200bff0 && |"###),
    wire .wmask,
    (deviceBytes r###"[15:8])
        mtime <= (mtime & ~byte_mask[127:64]) | ("###),
    wire .wdata,
    (deviceBytes r###"[127:64] & byte_mask[127:64]);
      else mtime <= mtime + 1;
      if (write && base == 32'h0c000000 && "###),
    wire .wmask,
    (deviceBytes r###"[4]) irq_priority <= "###),
    wire .wdata,
    (deviceBytes r###"[34:32];
      if ("###),
    wire .external_irq,
    (deviceBytes r###" && !in_service) pending <= 1;
      if (|claim) begin
        pending <= 0;
        in_service <= 1;
      end else if (|complete) in_service <= 0;
    end
  end
  integer i;
  always @* begin
    rdata = 0;
    for (i=0; i<N; i=i+1) begin
      if (base == 32'h02000000 + 16*(i/4)) rdata[32*(i%4)] = msip[i];
      if (base == 32'h02004000 + 16*(i/2)) rdata[64*(i%2)+:64] = compare_time[i];
    end
    if (base == 32'h0200bff0) rdata[127:64] = mtime;
    if (base == 32'h0c000000) rdata[34:32] = irq_priority;
    if (base == 32'h0c001000) rdata[1] = pending;
    for (i=0; i<C; i=i+1) begin
      if (base == 32'h0c002000 + 128*i) rdata[1] = enabled[i];
      if (base == 32'h0c200000 + 4096*i) begin
        rdata[2:0] = threshold[i];
        rdata[32] = claim[i];
      end
    end
  end
endmodule
"###)]

-- The boot ROM initializer is a parameter independent of the present
-- writer. Compare it on both sides, with a fixed byte span. Check all
-- surrounding text, including the memory ports and the complete writer.
def platform (rom : Bytes) : Bytes :=
  join [(deviceBytes r###"// Generated by CIRCT firtool-1.166.1
// VCS coverage exclude_file
module lines_1024x146(
  input fcClear,
  input  [9:0]   R0_addr,
  input          R0_en,
  input          R0_clk,
  output [145:0] R0_data,
  input  [9:0]   W0_addr,
  input          W0_en,
  input          W0_clk,
  input  [145:0] W0_data
);

  var logic [145:0] Memory[0:1023];
  var logic [1023:0] fcValid_0;
  always @(posedge W0_clk) begin
    if (W0_en)
      Memory[W0_addr] <= W0_data;
  end // always @(posedge)
  always @(posedge W0_clk) begin
    if (fcClear) begin
      fcValid_0 <= '0;
    end else begin
      if (W0_en)
        fcValid_0[W0_addr] <= 1'b1;
    end
  end // always @(posedge)
  assign R0_data = R0_en ? (Memory[R0_addr] & {{146{fcValid_0[R0_addr]}}}) : 146'bx;
endmodule


// Generated by CIRCT firtool-1.166.1
module NativePlatform(
  input          clock,
  input          reset,
  input          io_valid,
  input  [31:0]  io_address,
  input  [15:0]  io_wmask,
  output         io_ready,
  output [127:0] io_rdata,
  output         io_error,
  output         io_mem_valid,
  input          io_mem_ready,
  input          io_mem_error,
  input  [127:0] io_mem_rdata,
  input          io_refill_valid,
  input  [31:0]  io_refill_address,
  output         io_device_valid,
  input  [127:0] io_device_rdata,
  input          io_device_error
);

  wire                      _GEN;
  wire                      _GEN_0;
  wire      [9:0]           _io_refill_address_13to4;
  wire                      _GEN_1;
  wire      [1023:0]        _GEN_2;
  wire      [145:0]         _lines_ext_R0_data;
  wire      [2047:0][127:0] _GEN_3 =
    '{"###), rom, (deviceBytes r###"};
  wire                      _GEN_4 = io_address[31:28] == 4'h8;
  wire                      _GEN_5 =
    io_address[31:16] == 16'h200 | io_address[31:26] == 6'h3;
  wire                      _GEN_6 = io_address[31:16] == 16'h1;
  wire                      _GEN_7 = |io_wmask;
  var logic [1023:0]        present;
  always_ff @(posedge clock) begin
    if (reset)
      present <= 1024'h0;
    else begin
      automatic logic [1023:0] _GEN_8 = {1024{~(_GEN_0 & _GEN_1)}};
      automatic logic [1023:0] _GEN_9 = _GEN_8 | ~(1024'h1 << _GEN_2);
      present <=
        _GEN
          ? _GEN_9 & present | 1024'h1 << _io_refill_address_13to4
          : (_GEN_8 | _GEN_9) & present;
    end
  end // always_ff @(posedge)
  assign _GEN_2 = {1014'h0, io_address[13:4]};
  wire      [1023:0]        _GEN_10 = present >> _GEN_2;
  assign _GEN_1 = _GEN_10[0] & _lines_ext_R0_data[145:128] == io_address[31:14];
  wire                      _GEN_11 = io_valid & _GEN_4 & (_GEN_7 | ~_GEN_1);
  assign _io_refill_address_13to4 = io_refill_address[13:4];
  assign _GEN_0 = _GEN_11 & io_mem_ready & _GEN_7;
  assign _GEN = io_refill_valid & ~(_GEN_0 & io_refill_address[31:4] == io_address[31:4]);
  lines_1024x146 lines_ext (
    .fcClear (reset),
    .R0_addr (io_address[13:4]),
    .R0_en   (1'h1),
    .R0_clk  (clock),
    .R0_data (_lines_ext_R0_data),
    .W0_addr (_io_refill_address_13to4),
    .W0_en   (_GEN),
    .W0_clk  (clock),
    .W0_data ({io_refill_address[31:14], io_mem_rdata})
  );
  assign io_ready = ~_GEN_11 | io_mem_ready;
  assign io_rdata =
    _GEN_4
      ? (_GEN_1 ? _lines_ext_R0_data[127:0] : io_mem_rdata)
      : _GEN_6
          ? (io_address[15:4] < 12'h541 ? _GEN_3[io_address[14:4]] : 128'h0)
          : io_device_rdata;
  assign io_error =
    _GEN_4 ? _GEN_11 & io_mem_error : _GEN_6 ? _GEN_7 : ~_GEN_5 | io_device_error;
  assign io_mem_valid = _GEN_11;
  assign io_device_valid = io_valid & _GEN_5;
endmodule

"###)]

-- FIRRTL emits an ordinary always block and uses a replicated refill
-- mask. The two fixed templates have the same boot image and edge inputs.
def platformRef (rom : Bytes) : Bytes :=
  join [(deviceBytes r###"// Generated by CIRCT firtool-1.166.1
// VCS coverage exclude_file
module lines_1024x146(
  input fcClear,
  input  [9:0]   R0_addr,
  input          R0_en,
  input          R0_clk,
  output [145:0] R0_data,
  input  [9:0]   W0_addr,
  input          W0_en,
  input          W0_clk,
  input  [145:0] W0_data
);

  var logic [145:0] Memory[0:1023];
  var logic [1023:0] fcValid_0;
  always @(posedge W0_clk) begin
    if (W0_en)
      Memory[W0_addr] <= W0_data;
  end // always @(posedge)
  always @(posedge W0_clk) begin
    if (fcClear) begin
      fcValid_0 <= '0;
    end else begin
      if (W0_en)
        fcValid_0[W0_addr] <= 1'b1;
    end
  end // always @(posedge)
  assign R0_data = R0_en ? (Memory[R0_addr] & {{146{fcValid_0[R0_addr]}}}) : 146'bx;
endmodule


// Generated by CIRCT firtool-1.166.1
module NativePlatform(
  input          clock,
  input          reset,
  input          io_valid,
  input  [31:0]  io_address,
  input  [15:0]  io_wmask,
  output         io_ready,
  output [127:0] io_rdata,
  output         io_error,
  output         io_mem_valid,
  input          io_mem_ready,
  input          io_mem_error,
  input  [127:0] io_mem_rdata,
  input          io_refill_valid,
  input  [31:0]  io_refill_address,
  output         io_device_valid,
  input  [127:0] io_device_rdata,
  input          io_device_error
);

  wire      [145:0]         _lines_ext_R0_data;
  wire      [2047:0][127:0] _GEN =
    '{"###), rom, (deviceBytes r###"};
  wire                      _GEN_0 = io_address[31:28] == 4'h8;
  wire                      _GEN_1 =
    io_address[31:16] == 16'h200 | io_address[31:26] == 6'h3;
  wire                      _GEN_2 = io_address[31:16] == 16'h1;
  wire                      _GEN_3 = |io_wmask;
  var logic [1023:0]        present;
  wire      [1023:0]        _GEN_4 = {1014'h0, io_address[13:4]};
  wire      [1023:0]        _GEN_5 = present >> _GEN_4;
  wire                      _GEN_6 =
    _GEN_5[0] & _lines_ext_R0_data[145:128] == io_address[31:14];
  wire                      io_mem_valid_0 = io_valid & _GEN_0 & (_GEN_3 | ~_GEN_6);
  wire                      _GEN_7 = io_mem_valid_0 & io_mem_ready & _GEN_3;
  wire                      _GEN_8 =
    io_refill_valid & ~(_GEN_7 & io_refill_address[31:4] == io_address[31:4]);
  always @(posedge clock) begin
    if (reset)
      present <= 1024'h0;
    else
      present <=
        {1024{_GEN_8}} & 1024'h1 << io_refill_address[13:4]
        | ({1024{~(_GEN_7 & _GEN_6)}} | ~(1024'h1 << _GEN_4)) & present;
  end // always @(posedge)
  lines_1024x146 lines_ext (
    .fcClear (reset),
    .R0_addr (io_address[13:4]),
    .R0_en   (1'h1),
    .R0_clk  (clock),
    .R0_data (_lines_ext_R0_data),
    .W0_addr (io_refill_address[13:4]),
    .W0_en   (_GEN_8),
    .W0_clk  (clock),
    .W0_data ({io_refill_address[31:14], io_mem_rdata})
  );
  assign io_ready = ~io_mem_valid_0 | io_mem_ready;
  assign io_rdata =
    _GEN_0
      ? (_GEN_6 ? _lines_ext_R0_data[127:0] : io_mem_rdata)
      : _GEN_2
          ? (io_address[15:4] < 12'h541 ? _GEN[io_address[14:4]] : 128'h0)
          : io_device_rdata;
  assign io_error =
    _GEN_0 ? io_mem_valid_0 & io_mem_error : _GEN_2 ? _GEN_3 : ~_GEN_1 | io_device_error;
  assign io_mem_valid = io_mem_valid_0;
  assign io_device_valid = io_valid & _GEN_1;
endmodule

"###)]

noncomputable def rom : Bytes :=
  ⟨89291, (hwPlatform.data >>> (8*1631)) % 2^(8*89291)⟩

theorem hwBytes : native = render direct := by decide +kernel
theorem refBytes : reference = render direct := hwBytes
theorem hwWriter : hwPlatform = platform rom := by decide +kernel
theorem refWriter : refPlatform = platformRef rom := by decide +kernel

-- Inverse permutation from generated indices to adjacent pairs of
-- state slots in the lexicographically ordered fabric interface.
def contextSlot (c : Nat) :=
  slice 0x1003e0f03a0e0360d0320b82c0a82809824088200781c06016050120400e0300a020063f8fc3e8f83d8f43c8f03b8ec3a0e6390e2380de370da360d6348d0338cc328c8318c4308c02f0ba2e0b62d0b22c0ae2b0aa298a4288a02789c26898258942408e2308a22086210822007e1e8781d8741c8701b86c1a868190621805e1705a16056150521384c128481184410830068043a8d42f8a82487c1985000800 (10*c) 10

def hartSlot (c : Nat) :=
  slice 0x5e1765d1725b96c5a96859964589605795c56156551525414e5314a52146509404f93c4e9384d9344c9304b12a4a126491224811e4711a45914449104390c42908419045f97c5e970569444b91840900 (10*c) 10

abbrev Env := Signal → Nat
def pins (v : Array Nat) : Env
  | .reset => v[34]!
  | .external_irq => v[21]!
  | .valid => v[32184]!
  | .address => v[31367]!
  | .wdata => v[32219]!
  | .wmask => v[31392]!

def bit (x i : Nat) := slice x i 1 != 0
def reset (p : Env) := p .reset != 0
def write (p : Env) := (p .valid != 0) && (p .wmask != 0)
def strobe (p : Env) (i : Nat) := bit (p .wmask) i
def beat (p : Env) (addr : Nat) := slice (p .address) 4 28 == addr / 16
def masked (p : Env) (lo x : Nat) : Nat :=
  let byte := fun i => slice (p .wmask) (lo + i) 1 * 255
  let mask := (List.range 8).reverse.foldl (fun a i => (a * 256) ||| byte i) 0
  (x &&& (mask ^^^ (2^64 - 1))) ||| (slice (p .wdata) (8*lo) 64 &&& mask)
def contextNext (p : Env) (c en th : Nat) : Nat × Nat :=
  if reset p then (0,0)
  else if write p && strobe p 0 then
    (if beat p (0x0c002000 + 128*c) then slice (p .wdata) 1 1 else en,
     if beat p (0x0c200000 + 4096*c) then slice (p .wdata) 0 3 else th)
  else (en,th)
def hartNext (p : Env) (h cmp irq : Nat) : Nat × Nat :=
  let word := 4*(h%4)
  if reset p then (2^64-1,0)
  else
    (if write p && beat p (0x02004000 + 16*(h/2)) then masked p (8*(h%2)) cmp else cmp,
     if write p && beat p (0x02000000 + 16*(h/4)) && strobe p word then
       slice (p .wdata) (8*word) 1 else irq)

end BoomDevices
