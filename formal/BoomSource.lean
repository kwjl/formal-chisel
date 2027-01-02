import Lean.Elab.Command
import BoomShell
import BoomSoC
meta import Lean.Elab.Command
meta import Init

/- A small concrete SystemVerilog grammar for the BOOM port declarations,
   fcStart clocked block and the 58 continuous output assignments. All
   names and widths are derived from the 64-way wiring proof. The reader
   records the raw byte spans only. Parsing and selecting their semantics
   is done by kernel reduction, including the samples before and after
   the clock edge. Everything after this prefix is a separate obligation. -/
namespace CIRCTSSA.Shell.Source
open BoomSoC.Wiring
open BoomSRAM (Bytes join lines)
open BoomSRAM.Bytes (dec)
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000

structure Text where
  header : Bytes
  sequential : Bytes
  guards : Bytes

noncomputable section

def width (w : Nat) : Bytes :=
  if w == 1 then "" else join ["[",dec (w-1),":0]"]

def declLine (input : Bool) (p : Pin) : Bytes :=
  let suffix : Bytes := if p.2 == 1 then "        " else
    if p.2 ≤ 10 then "   " else if p.2 ≤ 100 then "  " else " "
  join [if input then "  input  " else "  output ",width p.2,suffix,p.1,",\n"]

def header : Bytes :=
  join ["module BoomTile(\n", declLine true ("clock",1), declLine true ("reset",1),
    lines links (fun p => declLine (receive.contains p) p),
    lines (floating.take 3) (declLine false),
    lines (pick tileInputs [26,25,23,24,22]) (declLine true),
    lines (floating.drop 3) (declLine false),
    declLine true ("auto_reset_vector_in",32), "  input  [9:0]   auto_hartid_in\n);\n"]

def outputs := (links.filter fun p => !(receive.contains p)) ++ floating

def clocked (s : Sample) (t : Test) : Bytes :=
  join ["\n  wire fcClear = reset;\n  var logic fcStart;\n  always @(posedge clock)\n    fcStart <= ",
    match s with | .reset => "reset" | .self => "fcStart",
    ";\n  wire fcReset = ",
    match t with | .either => "reset | fcStart" | .both => "reset & fcStart" | .bypass => "reset",
    ";\n"]

def assign (drive : Drive) (p : Pin) : Bytes :=
  let src := join ["fc_",p.1]
  let rhs := match drive with
    | .zeroHigh => join ["fcReset ? '0 : ",src]
    | .zeroLow => join ["fcReset ? ",src," : '0"]
    | .direct => src
  join ["  wire ",width p.2," ",src,";\n  assign ",p.1," = ",rhs,";\n"]

def guards (d : Drive) := lines outputs (assign d)

-- Ambiguity-free fixed ABI. A malformed or mixed-polarity sequence
-- cannot fall through to the supported normal circuit.
def parse (src : Text) : Option Program := do
  if src.header ≠ header then none else
    let (s,t) ← ([(Sample.reset,Test.either),(.self,.either),(.reset,.both),
      (.self,.both),(.reset,.bypass),(.self,.bypass)] : List (Sample × Test)).find?
      (fun p => decide (src.sequential = clocked p.1 p.2))
    let out ← [Drive.zeroHigh,.zeroLow,.direct].find? (fun d => decide (src.guards = guards d))
    return ⟨s,t,fun _ => out⟩

end

meta section
open Lean Elab Command

def capture (id : Name) (file : String) : CommandElabM Unit := do
  let bytes ← IO.FS.readBinFile file
  let some source := String.fromUTF8? bytes | throwError "non-UTF8 source"
  let name := "module BoomTile(\n"
  let [before,body] := source.splitOn ("\n" ++ name) | throwError "expected exactly one tile"
  let hd := (body.splitOn "\n);\n").head! ++ "\n);\n"
  let rest := (body.drop hd.length).toString
  let setup := (rest.splitOn "  wire ").take 3
  let process := String.intercalate "  wire " setup
  let boundary := (rest.splitOn "\n\n").head! ++ "\n"
  -- Keep even the separators. Use byte offsets for the actual slices.
  let pre := name ++ hd
  let offset := before.utf8ByteSize + 1
  let text := bytes.extract offset (offset + pre.utf8ByteSize + boundary.utf8ByteSize)
  let a := pre.utf8ByteSize
  let b := a + process.utf8ByteSize
  let part := fun (i j : Nat) =>
    let data := (text.extract i j).data
    mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit data.size)
      (mkRawNatLit (data.foldr (fun c n => c.toNat + n * 256) 0))
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkConst ``Text, hints := .regular 1, safety := .safe,
    value := mkApp3 (mkConst ``Text.mk) (part 0 a) (part a b) (part b text.size) }
end

run_cmd capture `CIRCTSSA.Shell.Source.rawHW "hw.BoomTile.sv"
run_cmd capture `CIRCTSSA.Shell.Source.rawRef "firrtl.BoomTile.sv"

theorem hwHeader : rawHW.header = header := by decide +kernel
theorem hwProcess : rawHW.sequential = clocked .reset .either := by decide +kernel
theorem hwGuards : rawHW.guards = guards .zeroHigh := by decide +kernel

theorem sameBytes : rawRef = rawHW := rfl

theorem hwParsed : parse rawHW = some normal := by
  rw [parse,hwHeader,hwProcess,hwGuards]
  simp [List.find?, normal]

theorem refParsed : parse rawRef = some normal := sameBytes.symm ▸ hwParsed

end CIRCTSSA.Shell.Source
