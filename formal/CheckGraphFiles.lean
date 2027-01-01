import Lean.Data.Json
import GraphImages
import GraphWire
import SVModule

/- Independent reader of the existing normalized SSA export. No Python
   packing routines, hashes, replay opcodes or private keep mask are inputs.
   This is the file boundary. The codec, the AST and the trace equalities
   are separate kernel theorems. -/
open CIRCTSSA
namespace CheckGraphFiles

def opcode : String → Option Kind
  | "hw.constant" | "hw.aggregate_constant" => some .constant
  | "comb.and" => some .and
  | "comb.or" => some .or
  | "comb.xor" => some .xor
  | "comb.add" => some .add
  | "comb.sub" => some .sub
  | "comb.mul" => some .mul
  | "comb.shl" => some .shl
  | "comb.shru" => some .shru
  | "comb.shrs" => some .shrs
  | "comb.concat" | "hw.array_create" | "hw.array_concat" => some .concat
  | "comb.mux" | "seq.reset" | "seq.enable" => some .mux
  | "comb.extract" => some .extract
  | "comb.replicate" => some .replicate
  | "comb.icmp.eq" | "comb.icmp.ceq" => some .eq
  | "comb.icmp.ne" | "comb.icmp.cne" => some .ne
  | "comb.icmp.ult" => some .ult
  | "comb.icmp.ule" => some .ule
  | "comb.icmp.slt" => some .slt
  | "comb.icmp.sle" => some .sle
  | "comb.icmp.ugt" => some .ugt
  | "comb.icmp.uge" => some .uge
  | "comb.icmp.sgt" => some .sgt
  | "comb.icmp.sge" => some .sge
  | "comb.parity" => some .parity
  | "hw.array_get" => some .arrayGet
  | "hw.array_inject" => some .arrayInject
  | "hw.bitcast" => some .bitcast
  | _ => none

def number (s : String) : Option Nat := do
  guard (s == "0" || !s.startsWith "0")
  s.toNat?

def operation (line : String) : Option Node := do
  let [k,w,a,b,c] := line.splitOn " " | none
  return ⟨← opcode k, ← number w, ← number a, ← number b, ← number c⟩

def signature (json : String) : Except String (Array Nat × Array Nat × Array Nat) := do
  let sig ← Lean.Json.parse json
  unless (← (← sig.getObjVal? "clock").getStr?) == "clock" do throw "expected clock"
  let sizes := fun key => do
    let ports : Array (String × Nat) ← Lean.fromJson? (← sig.getObjVal? key)
    return ports.map Prod.snd
  return (← sizes "inputs", ← sizes "outputs", ← sizes "state")

def readGraph (file : String) (header : Option String) : IO Graph := do
  let h ← IO.FS.Handle.mk file .read
  let json ← match header with
    | none => h.getLine
    | some path => IO.FS.readFile path
  let (ins,outs,regs) ← IO.ofExcept (signature json)
  let mut nodes := #[]
  let mut widths := ins ++ regs
  repeat
    let s ← h.getLine
    if s == "outputs\n" then break
    unless s.endsWith "\n" do throw (IO.userError "incomplete SSA body")
    let some n := operation (s.dropEnd 1).toString
      | throw (IO.userError s!"bad SSA node {nodes.size}")
    nodes := nodes.push n
    widths := widths.push n.width
  let results ← h.getLine
  unless results.endsWith "\n" && (← h.getLine).isEmpty do
    throw (IO.userError "incomplete or trailing SSA data")
  let mut ids := #[]
  for id in (results.dropEnd 1).toString.splitOn " " do
    let some i := number id | throw (IO.userError "bad SSA result")
    ids := ids.push i
  unless ids.size == outs.size + regs.size do throw (IO.userError "missing SSA result")
  return ⟨ins, outs, regs, nodes.toList, ids.toList, widths⟩

def check (stem path : String) (g : Graph) (header : Option String) (verify : Bool) : IO Unit := do
  let expected := Wire.serialize g
  unless (Wire.serialize (← readGraph (path ++ ".ssa") header)).data == expected.data do
    throw (IO.userError s!"{stem}: SSA differs from the theorem's graph")
  let fcg := stem ++ ".fcg"
  unless verify do IO.FS.writeBinFile fcg expected
  let bytes ← IO.FS.readBinFile fcg
  unless bytes.data == expected.data do throw (IO.userError s!"{stem}: stale or corrupt graph")
  let some loaded := Wire.decode bytes | throw (IO.userError s!"{stem}: invalid wire encoding")
  let sv := (SV.emit loaded).render stem
  let target := stem ++ ".sv"
  unless verify do IO.FS.writeFile target sv
  unless (← IO.FS.readFile target) == sv do throw (IO.userError s!"{stem}: RTL rendering differs")
  IO.println s!"PASS {stem} {g.body.length} operations {g.state.size} registers {bytes.size} bytes"

end CheckGraphFiles

def main (args : List String) : IO Unit := do
  let [tile, mode] := args | throw (IO.userError "expected TILE_DIR emit|verify")
  unless mode == "emit" || mode == "verify" do throw (IO.userError "unknown mode")
  let verify := mode == "verify"
  CheckGraphFiles.check "TileHW" (tile ++ "/hw") Images.tileHW none verify
  CheckGraphFiles.check "TileRef" (tile ++ "/firrtl") Images.tileRef none verify
  CheckGraphFiles.check "FabricHW" "hw" Images.sharedHW (some "hw.json") verify
  CheckGraphFiles.check "FabricRef" "firrtl" Images.sharedRef (some "firrtl.json") verify
