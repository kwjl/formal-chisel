import BoomInbound
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

namespace CIRCTSSA.Shell.Inbound
open BoomSRAM (Bytes join lines)
open Channels
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

def requests (k : Bytes → Bytes) :=
  lines [qb,qd] fun q =>
    lines (("valid" : Bytes) :: (FIFO.fields q).map (fun f => join ["bits_",f])) fun p =>
      k (join [q.ch,"_",p])

def routing (hw : Bool) :=
  let bridge := fun (p : Bytes) => join ["_buffer_3_auto_in_",p]
  let external := requests fun p => pinLine (join ["auto_out_",p]) 24 (join ["auto_buffer_out_",p]) false
  join ["  TLBuffer_a32d128s4k4z4c buffer (\n",
    if hw then join [
      requests (fun p => pinLine (join ["auto_out_",p]) 24 (bridge p) false),
      "  TLBuffer_a32d128s4k4z4c_1 buffer_3 (\n",
      requests (fun p => pinLine (join ["auto_in_",p]) 24 (bridge p) false)]
    else "", external, if hw then requests fun p =>
      join ["  assign auto_in_",p," = auto_out_",p,";\n"] else ""]

meta section
open Lean Elab Command

def capture (id : Name) (path : String) (hw : Bool) : CommandElabM Unit := do
  let txt ← IO.FS.readFile path
  let [_,tail] := txt.splitOn "\nmodule BoomTile(\n" | throwError "expected one BoomTile"
  let tile := (tail.splitOn "\nendmodule").head!
  let pick := fun (s p : String) => String.join (((s.splitOn "\n").filter fun l =>
    ["b_valid","b_bits_","d_valid","d_bits_"].any (fun suffix => l.startsWith (p ++ suffix))).map (· ++ "\n"))
  let mut raw := ""
  for instanceName in (if hw then ["buffer","buffer_3"] else ["buffer"]) do
    let first := if instanceName == "buffer" then "  TLBuffer_a32d128s4k4z4c buffer (\n"
      else "  TLBuffer_a32d128s4k4z4c_1 buffer_3 (\n"
    let [_,rest] := tile.splitOn first | throwError "expected one instance {instanceName}"
    let body := (rest.splitOn "\n  );").head!
    raw := raw ++ first
    if instanceName == "buffer_3" then raw := raw ++ pick body "    .auto_in_"
    raw := raw ++ pick body "    .auto_out_"
  if hw then
    let [_,b] := txt.splitOn "\nmodule TLBuffer_a32d128s4k4z4c_1(\n" | throwError "expected bypass"
    raw := raw ++ pick (b.splitOn "\nendmodule").head! "  assign auto_in_"
  let data := raw.toUTF8.data
  let value := mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit data.size)
    (mkRawNatLit (data.foldr (fun c n => c.toNat + 256*n) 0))
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkConst ``Bytes, hints := .regular 1, safety := .safe, value }
end

run_cmd capture `CIRCTSSA.Shell.Inbound.rawHW "hw.BoomTile.sv" true
run_cmd capture `CIRCTSSA.Shell.Inbound.rawRef "firrtl.BoomTile.sv" false

theorem capturedHW : rawHW = routing true := by decide +kernel
theorem capturedRef : rawRef = routing false := by decide +kernel
end CIRCTSSA.Shell.Inbound
