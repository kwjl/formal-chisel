import Lean.Elab.Command
import BoomSource
meta import Lean.Elab.Command
meta import Init

/- Check the two spellings of the non-TileLink outputs guarded by BoomSource.
   The native backend exposes the instruction fields on BoomCore. FIRRTL
   ties them off directly on the tile. Time and ROB empty are live in both.
   The byte boundary ends at the counter, index and valid registers. -/
namespace CIRCTSSA.Shell.Status
open BoomSoC.Wiring
open BoomSRAM (Bytes lines join)
open BoomSRAM.Bytes (dec)
set_option maxRecDepth 48000
set_option maxHeartbeats 25000000

noncomputable section

def spaces (n : Nat) := join (List.replicate n (" " : Bytes))
def insns := (floating.drop 11).take 24
def live := floating.drop 35
def valid (p : Pin) := (["auto_trace_source_out_insns_0_valid",
  "auto_trace_source_out_insns_1_valid","auto_trace_source_out_insns_2_valid"] : List Bytes).contains (p.1 : Bytes)
def corePins (hw : Bool) := (if hw then insns else []) ++ live

def coreName (p : Pin) : Bytes :=
  let n := (Bytes.str "auto_trace_source_out_").size
  let b := Bytes.str p.1
  join ["io_trace_", ⟨b.size-n, b.data >>> (n*8)⟩]

def zero (name : Bytes) (w : Nat) : Bytes :=
  join ["  assign ",name," = ",dec w,"'h0;\n"]

def port (hw : Bool) (p : Pin) : Bytes :=
  let field := coreName p
  join ["    .",field,spaces (31-field.size),"(",
    if valid p then "/* unused */" else join ["fc_",p.1],
    if !hw && (p.1 : Bytes) == "auto_trace_source_out_custom_rob_empty" then ")\n" else "),\n"]

def tileText (hw : Bool) :=
  let tied := if hw then floating.take 11 ++ insns.filter valid else floating.take 35
  join ["module BoomTile(\n", "  BoomCore core (\n", lines (corePins hw) (port hw),
    lines tied fun p => zero (join ["fc_",p.1]) p.2]

def decl (hw : Bool) (p : Pin) :=
  let w := Source.width p.2
  join ["  output ",w,spaces (7-w.size),coreName p,
    if !hw && (p.1 : Bytes) == "auto_trace_source_out_custom_rob_empty" then "\n" else ",\n"]

def coreText (hw : Bool) :=
  join ["module BoomCore(\n", lines (corePins hw) (decl hw),
    "  wire                 _rob_io_empty;\n",
    "  Rob rob (\n", "    .io_empty                       (_rob_io_empty),\n",
    "  CSRFile csr (\n", "    .io_time                    (io_trace_time),\n",
    if hw then lines insns (fun p => zero (coreName p) p.2) else "",
    "  assign io_trace_custom_rob_empty = _rob_io_empty;\n"]

def csrText (hw : Bool) :=
  let name : Bytes := if hw then "_GEN_172" else "io_time_0"
  join ["module CSRFile(\n", "  output [63:0] io_time,\n",
    "  var logic [5:0]  small_1;\n", "  var logic [57:0] large_1;\n",
    "  wire      [63:0] ",name," = {large_1, small_1};\n",
    "  assign io_time = ",name,";\n"]

def regName (bank row : Nat) :=
  join ["rob_val_", if bank == 0 then "" else join [dec bank,"_"], dec row]

def regs (hw : Bool) :=
  let indent : Bytes := if hw then " " else ""
  join ["module Rob(\n", "  output        io_empty,\n",
    if hw then join [lines (List.range 7) fun i =>
      join [if [2,4,6].contains i then "  wire      [31:0]       " else "  wire                   ",
        "_GEN_",dec (2065+i),";\n"]] else "  wire                  empty;\n",
    "  var logic [4:0]       ",indent,"rob_head;\n",
    "  var logic [4:0]       ",indent,"rob_tail;\n",
    lines (List.range 3) fun bank => lines (List.range 32) fun row =>
      join ["  var logic             ",indent,regName bank row,";\n"]]

-- In each packed word the rightmost element supplies bit zero.
def concat (bank : Nat) :=
  lines (List.range 32).reverse fun i =>
    join [if i == 31 then "    {{" else "     {",regName bank i,
      if i == 0 then "}};\n" else "},\n"]

def hwBank (bank : Nat) :=
  let v := dec (2067+2*bank)
  join ["  assign _GEN_",v," =\n",concat bank,"  assign _GEN_",dec (2066+2*bank),
        " = _GEN_",v,"[rob_head];\n"]

def refBank (bank : Nat) :=
  join ["  wire      [31:0]      _GEN_",dec ([32,1066,1522][bank]!)," =\n",concat bank]

def robText (hw : Bool) :=
  if hw then join [
    "  wire                   _GEN_2195 = rob_head == rob_tail;\n",
    lines [2,1,0] hwBank,
    "  wire      [2:0]        _GEN_2196 = {_GEN_2070, _GEN_2068, _GEN_2066};\n",
    "  assign _GEN_2065 = _GEN_2195 & _GEN_2196 == 3'h0;\n",
    "  assign io_empty = _GEN_2065;\n"]
  else join [lines [0,1,2] refBank,
    "  wire                  _empty_T = rob_head == rob_tail;\n",
    "  assign empty =\n",
    "    _empty_T & {_GEN_1522[rob_head], _GEN_1066[rob_head], _GEN_32[rob_head]} == 3'h0;\n",
    "  assign io_empty = empty;\n"]

end

structure Text where
  tile : Bytes
  core : Bytes
  csr : Bytes
  registers : Bytes
  rob : Bytes

meta section
open Lean Elab Command

-- Preserve the spelling and order of complete source lines. The selectors
-- locate names, never the expected values, widths, right sides or indices.
def capture (id : Name) (file : String) (hw : Bool) : CommandElabM Unit := do
  let bytes ← IO.FS.readBinFile file
  let some src := String.fromUTF8? bytes | throwError "non-UTF8 source"
  let modules := src.splitOn "\nmodule "
  let getModule := fun (name : String) => do
    let [body] := modules.filter (·.startsWith (name ++ "(\n"))
      | throwError "expected unique module {name}"
    let [m,_] := body.splitOn "\nendmodule\n" | throwError "unterminated module {name}"
    return ("module " ++ m).splitOn "\n"
  let select := fun (rows : List String) (pred : String → Bool) =>
    String.join ((rows.filter pred).map (· ++ "\n"))
  let instanceLines := fun (rows : List String) (inst : String) (pin : String) => do
    let [start] := rows.filter (·.endsWith (" " ++ inst ++ " ("))
      | throwError "missing or duplicate instance {inst}"
    let rest := rows.dropWhile (· != start)
    let ports := rest.takeWhile (· != "  );")
    if ports.length == rest.length then throwError "unterminated instance {inst}"
    return select ports fun line => line == start || line.startsWith ("    ." ++ pin)
  let t ← getModule "BoomTile"
  let c ← getModule "BoomCore"
  let tile := t.head! ++ "\n" ++ (← instanceLines t "core" "io_trace_") ++
    select t (fun s => s.startsWith "  assign fc_auto_" && !s.startsWith "  assign fc_auto_buffer_")
  let core := select c (fun s => s.startsWith "module " ||
    (s.startsWith "  output " && s.contains " io_trace_") ||
    (s.startsWith "  wire " && s.endsWith " _rob_io_empty;")) ++
    (← instanceLines c "rob" "io_empty ") ++ (← instanceLines c "csr" "io_time ") ++
    select c (·.startsWith "  assign io_trace_")
  let csr := select (← getModule "CSRFile") fun s =>
    s.startsWith "module " || (s.startsWith "  output " && s.contains " io_time,") ||
    (s.startsWith "  var logic " && (s.endsWith " small_1;" || s.endsWith " large_1;")) ||
    (s.startsWith "  wire " && s.contains (if hw then " _GEN_172 =" else " io_time_0 =")) ||
    s.startsWith "  assign io_time "
  let r ← getModule "Rob"
  let nets := ["_GEN_2065","_GEN_2066","_GEN_2067","_GEN_2068","_GEN_2069","_GEN_2070","_GEN_2071"]
  let registers := select r fun s =>
    s.startsWith "module " || (s.startsWith "  output " && s.contains " io_empty,") ||
    (s.startsWith "  var logic " && (s.endsWith " rob_head;" || s.endsWith " rob_tail;" ||
      s.contains " rob_val_")) ||
    (s.startsWith "  wire " && (if hw then nets.any fun n => s.endsWith (" " ++ n ++ ";")
      else s.endsWith " empty;"))
  -- Include all continuation lines through each semicolon so that a
  -- reordered lane, an extra term, or a changed selector is observable.
  let mut rob := ""
  let mut more := false
  for s in r do
    if more || s.startsWith "  assign io_empty " ||
        (if hw then
          (s.startsWith "  assign _GEN_" && nets.any (fun n => s.startsWith ("  assign " ++ n ++ " "))) ||
          (s.startsWith "  wire " && (s.contains " _GEN_2195 =" || s.contains " _GEN_2196 ="))
        else s.startsWith "  assign empty " || (s.startsWith "  wire " &&
          ["_empty_T","_GEN_32","_GEN_1066","_GEN_1522"].any (fun n => s.contains (" " ++ n ++ " =")))) then
      rob := rob ++ s ++ "\n"
      more := !s.endsWith ";"
  if more then throwError "unterminated Rob driver"
  let pack := fun (s : String) =>
    let a := s.toUTF8.data
    mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit a.size)
      (mkRawNatLit (a.foldr (fun c n => c.toNat + n * 256) 0))
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkConst ``Text, hints := .regular 1, safety := .safe,
    value := mkAppN (mkConst ``Text.mk) (#[tile,core,csr,registers,rob].map pack) }
end

run_cmd capture `CIRCTSSA.Shell.Status.rawHW "hw.BoomTile.sv" true
run_cmd capture `CIRCTSSA.Shell.Status.rawRef "firrtl.BoomTile.sv" false

def Certified : Prop :=
  floating.length = 37 ∧ live = [("auto_trace_source_out_time",64),
    ("auto_trace_source_out_custom_rob_empty",1)] ∧
  rawHW.tile = tileText true ∧ rawRef.tile = tileText false ∧
  rawHW.core = coreText true ∧ rawRef.core = coreText false ∧
  rawHW.csr = csrText true ∧ rawRef.csr = csrText false ∧
  rawHW.registers = regs true ∧ rawRef.registers = regs false ∧
  rawHW.rob = robText true ∧ rawRef.rob = robText false

theorem checked : Certified := by
  unfold Certified
  repeat' apply And.intro
  all_goals decide +kernel

end CIRCTSSA.Shell.Status
