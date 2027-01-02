import BoomFabricSourceGraph
import SVTrace
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- Two-state semantics for NativeResponses. Read all the operands of an
   edge from the old state. The array declaration [0:15] puts sector 0
   at the most significant end. The packed vector [15:0] has the
   opposite order. Keep those indexing conventions independent. -/
namespace BoomFabricSource
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

open BoomSRAM (Bytes join)
meta section
open Lean Elab Command

def capture (id : Name) (file : String) : CommandElabM Unit := do
  let data := (← IO.FS.readBinFile file).data
  let bytes := mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit data.size)
      (mkRawNatLit (data.foldr (fun c n => c.toNat + n * 256) 0))
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkConst ``Bytes, hints := .regular 1, safety := .safe,
    value := bytes }
end

run_cmd capture `BoomFabricSource.native "hw.NativeResponses.sv"
run_cmd capture `BoomFabricSource.reference "firrtl.NativeResponses.sv"

inductive Pin where
  | valid | ready | error | mem_valid | address | wmask | rdata | tag | mem_resp_valid | mem_resp_tag | mem_resp_error | mem_resp_data | local_valid | local_tag | local_error | local_data | reading | sector | reset | mem_resp_ready

def Pin.text : Pin → String
  | .valid => "valid"
  | .ready => "ready"
  | .error => "error"
  | .mem_valid => "mem_valid"
  | .address => "address"
  | .wmask => "wmask"
  | .rdata => "rdata"
  | .tag => "tag"
  | .mem_resp_valid => "mem_resp_valid"
  | .mem_resp_tag => "mem_resp_tag"
  | .mem_resp_error => "mem_resp_error"
  | .mem_resp_data => "mem_resp_data"
  | .local_valid => "local_valid"
  | .local_tag => "local_tag"
  | .local_error => "local_error"
  | .local_data => "local_data"
  | .reading => "reading"
  | .sector => "sector"
  | .reset => "reset"
  | .mem_resp_ready => "mem_resp_ready"

instance : Coe Pin Bytes := ⟨fun p => BoomSRAM.Bytes.str p.text⟩

inductive Test where
  | signal (name : Pin)
  | inv (a : Test)
  | both (a b : Test)
  | either (a b : Test)
  | zero (name : Pin)
  | indexed (name addr : Pin)

def Test.text : Test → Bytes
  | .signal n => n
  | .inv a => join ["!",a.text]
  | .both a b => join [a.text," && ",b.text]
  | .either a b => join ["(",a.text," || ",b.text,")"]
  | .zero n => join ["!(|",n,")"]
  | .indexed n i => join [n,"[",i,"]"]

abbrev Env := Pin → Nat

def Test.eval (u : Env) : Test → Bool
  | .signal n => u n != 0
  | .inv a => !a.eval u
  | .both a b => a.eval u && b.eval u
  | .either a b => a.eval u || b.eval u
  | .zero n => u n == 0
  | .indexed n i => ((u n / 2 ^ (u i)) % 2 != 0)

structure Mux where
  test : Test
  yes : Pin
  no : Pin

def Mux.text (m : Mux) := join [m.test.text," ? ",m.yes," : ",m.no]
def Mux.eval (m : Mux) (u : Env) := if m.test.eval u then u m.yes else u m.no

structure Module where
  pause : Test
  ready : Test
  valid : Test
  error : Mux
  tag : Mux
  data : Mux
  refill : Test
  refillIndex : Pin
  reset : Test
  localValid : Test
  accepted : Test
  memory : Test
  readingIndex : Pin
  reading : Test
  sectorIndex : Pin
  sector : Pin
  tagRhs : Pin
  errorRhs : Pin
  dataRhs : Pin

open Test in
def responses : Module :=
  let v := signal .local_valid
  let r := inv (signal .reset)
  let m := signal .mem_resp_valid
  let fire := both (signal .valid) (signal .ready)
  ⟨both v m, both r (inv v), both r (either v m),
   ⟨v, .local_error, .mem_resp_error⟩, ⟨v, .local_tag, .mem_resp_tag⟩,
   ⟨v, .local_data, .mem_resp_data⟩,
   both (both (both m (signal .mem_resp_ready)) (inv (signal .mem_resp_error)))
     (indexed .reading .mem_resp_tag), .mem_resp_tag,
   signal .reset, both fire (inv (signal .mem_valid)), fire, signal .mem_valid,
   .tag, zero .wmask, .tag, .address, .tag, .error, .rdata⟩

-- Fixed declaration/reset ABI, continuous outputs and clocked destinations.
-- All variable guards, dynamic indices and update sources are printed by
-- the corresponding evaluator objects, not taken from a preprocessed file.
def Module.render (m : Module) : Bytes :=
  join ["// Merge one-cycle cache, ROM and MMIO hits with out-of-order RAM replies.\n",
    ("// The manager consumes one response per cycle. If both are ready, retire\n" : Bytes),
    ("// the local result and pause the request port so RAM wins the next cycle.\n" : Bytes),
    ("module NativeResponses (\n" : Bytes),
    ("  input wire clock,\n" : Bytes),
    ("  input wire reset,\n" : Bytes),
    ("  input wire valid,\n" : Bytes),
    ("  input wire ready,\n" : Bytes),
    ("  input wire error,\n" : Bytes),
    ("  input wire mem_valid,\n" : Bytes),
    ("  input wire [31:0] address,\n" : Bytes),
    ("  input wire [15:0] wmask,\n" : Bytes),
    ("  input wire [127:0] rdata,\n" : Bytes),
    ("  input wire [3:0] tag,\n" : Bytes),
    ("  input wire mem_resp_valid,\n" : Bytes),
    ("  input wire [3:0] mem_resp_tag,\n" : Bytes),
    ("  input wire mem_resp_error,\n" : Bytes),
    ("  input wire [127:0] mem_resp_data,\n" : Bytes),
    ("  output wire mem_resp_ready,\n" : Bytes),
    ("  output wire refill_valid,\n" : Bytes),
    ("  output wire [31:0] refill_address,\n" : Bytes),
    ("  output wire pause,\n" : Bytes),
    ("  output wire resp_valid,\n" : Bytes),
    ("  output wire resp_error,\n" : Bytes),
    ("  output wire [3:0] resp_tag,\n" : Bytes),
    ("  output wire [127:0] resp_data\n" : Bytes),
    (");\n" : Bytes),
    ("  reg local_valid, local_error;\n" : Bytes),
    ("  reg [3:0] local_tag;\n" : Bytes),
    ("  reg [127:0] local_data;\n" : Bytes),
    ("  reg [27:0] sector [0:15];\n" : Bytes),
    ("  reg [15:0] reading;\n" : Bytes),
    ("\n" : Bytes),
    ("  assign pause = " : Bytes),
    m.pause.text,
    (";\n" : Bytes),
    ("  assign mem_resp_ready = " : Bytes),
    m.ready.text,
    (";\n" : Bytes),
    ("  assign resp_valid = " : Bytes),
    m.valid.text,
    (";\n" : Bytes),
    ("  assign resp_error = " : Bytes),
    m.error.text,
    (";\n" : Bytes),
    ("  assign resp_tag = " : Bytes),
    m.tag.text,
    (";\n" : Bytes),
    ("  assign resp_data = " : Bytes),
    m.data.text,
    (";\n" : Bytes),
    ("  assign refill_valid = " : Bytes),
    m.refill.text,
    (";\n" : Bytes),
    ("  assign refill_address = {sector[" : Bytes),
    (m.refillIndex : Bytes),
    ("], 4'b0};\n" : Bytes),
    ("\n" : Bytes),
    ("  // A manager tag remains unique until its matching response transfers.\n" : Bytes),
    ("  // Record the lookup address before the request wires can change.\n" : Bytes),
    ("  always @(posedge clock) begin\n" : Bytes),
    ("    if (" : Bytes),
    m.reset.text,
    (") begin\n" : Bytes),
    ("      local_valid <= 0;\n" : Bytes),
    ("      local_error <= 0;\n" : Bytes),
    ("      local_tag <= 0;\n" : Bytes),
    ("      local_data <= 0;\n" : Bytes),
    ("      reading <= 0;\n" : Bytes),
    ("      sector <= '{default:'0};\n" : Bytes),
    ("    end\n" : Bytes),
    ("    else begin\n" : Bytes),
    ("      local_valid <= " : Bytes),
    m.localValid.text,
    (";\n" : Bytes),
    ("      if (" : Bytes),
    m.accepted.text,
    (") begin\n" : Bytes),
    ("        if (" : Bytes),
    m.memory.text,
    (") begin\n" : Bytes),
    ("          reading[" : Bytes),
    (m.readingIndex : Bytes),
    ("] <= " : Bytes),
    m.reading.text,
    (";\n" : Bytes),
    ("          sector[" : Bytes),
    (m.sectorIndex : Bytes),
    ("] <= " : Bytes),
    (m.sector : Bytes),
    ("[31:4];\n" : Bytes),
    ("        end else begin\n" : Bytes),
    ("          local_tag <= " : Bytes),
    (m.tagRhs : Bytes),
    (";\n" : Bytes),
    ("          local_error <= " : Bytes),
    (m.errorRhs : Bytes),
    (";\n" : Bytes),
    ("          local_data <= " : Bytes),
    (m.dataRhs : Bytes),
    (";\n" : Bytes),
    ("        end\n" : Bytes),
    ("      end\n" : Bytes),
    ("    end\n" : Bytes),
    ("  end\n" : Bytes),
    ("endmodule\n" : Bytes)]

theorem hwBytes : native = responses.render := by decide +kernel
theorem refBytes : reference = responses.render := by decide +kernel

end BoomFabricSource

namespace BoomFabricSource
open CIRCTSSA

structure Registers where
  data : Nat
  error : Nat
  tag : Nat
  valid : Nat
  reading : Nat
  sectors : Nat

structure Outputs where
  pause : Nat
  ready : Nat
  valid : Nat
  error : Nat
  tag : Nat
  data : Nat
  refill : Nat
  address : Nat

def Module.outputs (m : Module) (u : Env) : Outputs :=
  let ready := (m.ready.eval u).toNat
  let wires : Env := fun p => match p with | .mem_resp_ready => ready | k => u k
  let pos := (15 - u m.refillIndex) * 28
  ⟨(m.pause.eval u).toNat, ready, (m.valid.eval u).toNat, m.error.eval u,
   m.tag.eval u, m.data.eval u, (m.refill.eval wires).toNat, slice (u .sector) pos 28 * 16⟩

def setReading (old i : Nat) (reading : Bool) :=
  (old &&& (2 ^ i ^^^ 65535)) ||| (reading.toNat * 2^i)

def Module.next (m : Module) (u : Env) : Registers :=
  let fire := m.accepted.eval u
  let mem := m.memory.eval u
  let localWrite := fire && !mem
  let issued := fire && mem
  if m.reset.eval u then ⟨0,0,0,0,0,0⟩ else
    ⟨if localWrite then u m.dataRhs else u .local_data,
     if localWrite then u m.errorRhs else u .local_error,
     if localWrite then u m.tagRhs else u .local_tag,
     (m.localValid.eval u).toNat,
     if issued then setReading (u .reading) (u m.readingIndex) (m.reading.eval u)
       else u .reading,
     if issued then Memory.inject 448 28 (u .sector) (15 - u m.sectorIndex) (slice (u m.sector) 4 28)
       else u .sector⟩

def execute (src : BoomSRAM.Bytes) (u : Env) :=
  if src = responses.render then some (responses.outputs u, responses.next u) else none

end BoomFabricSource
