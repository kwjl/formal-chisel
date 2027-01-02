import BoomSource
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- Four physical registers in the native tile are absent from the logical
   signature. Parse their complete writers independently. All other cones,
   including the PTW arbitration and the CSR write enable, are arbitrary.
   The proof concerns these registers, including *old* aux_count at an
   active edge. No assumption on what other logic does before clear. -/
namespace CIRCTSSA.Shell.Elision
open BoomSRAM (Bytes join)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

structure State where
  vs : BitVec 2
  count : BitVec 2
  reserved : BitVec 10
  offset : BitVec 12

structure Inputs where
  clear : Bool
  csrReset : Bool
  writeVS : Bool
  aux : Bool
  gen10 : Bool
  stage2 : Bool
  gen24 : Bool
  addr : BitVec 9

inductive Enable where
  | writeVS | aux | offset
  deriving DecidableEq

def Enable.render : Enable → Bytes
  | .writeVS => "_GEN_57"
  | .aux => "_GEN_4"
  | .offset => "_GEN_10 & stage2 & _GEN_24"

def Enable.eval (u : Inputs) : Enable → Bool
  | .writeVS => u.writeVS
  | .aux => u.aux
  | .offset => u.gen10 && u.stage2 && u.gen24

structure Writers where
  vs : Enable
  count : Enable
  reserved : Enable
  offset : Enable
  level : BitVec 2

def Writers.step (p : Writers) (q : State) (u : Inputs) : State :=
  let gated := fun {n : Nat} (e : Enable) (data prev : BitVec n) =>
    if u.clear then 0 else if e.eval u then data else prev
  ⟨if u.clear || u.csrReset then 0 else if p.vs.eval u then 0 else q.vs,
   gated p.count 0 q.count, gated p.reserved 0 q.reserved,
   gated p.offset (if q.count = p.level then u.addr ++ 0#3 else 0) q.offset⟩

def short (name width range : Bytes) (e : Enable) :=
  join ["  var logic ",range,name,";\n  always_ff @(posedge clock)\n    ",name,
        " <= fcClear ? '0 : (",e.render," ? ",width,"'h0 : ",name,");\n"]

def Writers.render (p : Writers) : List Bytes :=
  [join ["  var logic [1:0]  reg_mstatus_vs;\n  always_ff @(posedge clock) begin\n",
    "    if (fcClear) begin\n      reg_mstatus_vs <= '0;\n    end else begin\n",
    "    if (reset)\n      reg_mstatus_vs <= 2'h0;\n    else\n      reg_mstatus_vs <= ",
    p.vs.render, " ? 2'h0 : reg_mstatus_vs;\n  end // always_ff @(posedge)\n  end // fcClear\n"],
   short "aux_count" "2" "[1:0]       " p.count,
   short "aux_pte_reserved_for_future" "10" "[9:0]       " p.reserved,
   join ["  var logic [11:0]      gpa_pgoff;\n  always_ff @(posedge clock) begin\n",
    "    if (fcClear) begin\n      gpa_pgoff <= '0;\n    end else\n    gpa_pgoff <=\n      ",
    p.offset.render,"\n        ? (aux_count == 2'h",Bytes.dec p.level.toNat,
    " ? {_r_req_addr_8to0_0, 3'h0} : 12'h0)\n        : gpa_pgoff;\n  end // fcClear\n"]]

def netlist : Writers := ⟨.writeVS,.aux,.aux,.offset,2⟩

-- Record raw, contiguous lines, without interpreting any operators or
-- assignments. The selectors do not provide the widths or clock edges.
open Lean Elab Command in
run_cmd do
  let bytes ← IO.FS.readBinFile "hw.BoomTile.sv"
  let some source := String.fromUTF8? bytes | throwError "non-UTF8 tile"
  let mut pieces := #[]
  for (n, len) in [("reg_mstatus_vs",11),("aux_count",3),
      ("aux_pte_reserved_for_future",3),("gpa_pgoff",10)] do
    let kind := if n == "reg_mstatus_vs" then "CSRFile" else "PTW"
    let head := "\nmodule " ++ kind ++ "(\n"
    let [before,rest] := source.splitOn head | throwError "expected one {kind}"
    let lines := ((rest.splitOn "\nendmodule").head!.splitOn "\n").toArray
    let mut found := #[]
    let mut offset := before.utf8ByteSize + head.utf8ByteSize
    for s in lines, i in [:lines.size] do
      if s.startsWith "  var logic " && s.endsWith (" " ++ n ++ ";") then
        found := found.push (offset,i)
      offset := offset + s.utf8ByteSize + 1
    unless found.size == 1 do throwError "missing or duplicate declaration {n}"
    let (base,i) := found[0]!
    let size := (lines.extract i (i+len)).foldl (fun total s => total + s.utf8ByteSize + 1) 0
    let b := (bytes.extract base (base + size)).data
    pieces := pieces.push (mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit b.size)
      (mkRawNatLit (b.foldr (fun c x => c.toNat + 256*x) 0)))
  let ty := mkConst ``Bytes
  let value := pieces.foldr (fun item rest =>
    mkApp3 (mkConst ``List.cons [.zero]) ty item rest) (mkApp (mkConst ``List.nil [.zero]) ty)
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := `CIRCTSSA.Shell.Elision.original, levelParams := [],
    type := mkApp (mkConst ``List [.zero]) ty, hints := .regular 1, safety := .safe, value }

theorem source : original = netlist.render := by decide +kernel

def zero : State := ⟨0,0,0,0⟩

theorem reset (q : State) (u : Inputs) (h : u.clear = true) : netlist.step q u = zero := by
  simp [Writers.step,h,zero]

theorem invariant (u : Inputs) : netlist.step zero u = zero := by
  simp [Writers.step,zero,netlist,show (0#2) ≠ 2#2 by decide]

def history (p : Writers) (q : State) : List Inputs → List State
  | [] => []
  | u :: tail => let r := p.step q u; r :: history p r tail

theorem after (xs : List Inputs) : history netlist zero xs = List.replicate xs.length zero := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [history,invariant,ih,List.length_cons,List.replicate_succ]

theorem eliminated (q : State) (u : Inputs) (h : u.clear = true) (xs : List Inputs) :
    original = netlist.render ∧ history netlist q (u :: xs) = zero :: List.replicate xs.length zero :=
  ⟨source,by rw [history,reset q u h,after]⟩

end CIRCTSSA.Shell.Elision
