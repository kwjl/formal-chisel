import BoomFIFO
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- Concrete clocked statements and SRAM input assignments in the two
   BOOM exports. The front-end queue reads and combinational control
   equations are in BoomChannelsText. This module checks the other
   direction of the same instances and the master crossbar. -/
namespace CIRCTSSA.Shell.FIFO
open Channels
open BoomSRAM (Bytes join lines)
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000

noncomputable section

def writer (hw : Bool) (target condition value : Bytes) :=
  let suffix : Bytes := if hw then "_ff" else ""
  join ["  always",suffix," @(posedge clock) begin\n",
    "    if (fcClear) begin\n      ",target," <= '0;\n    end else begin\n",
    "    if (reset)\n      ",target," <= 1'h0;\n",
    if hw then join ["    else\n      ",target," <= ",condition," ? ",value," : ",target,";\n"]
    else join ["    else if (",condition,")\n      ",target," <= ",value,";\n"],
    "  end // always",suffix," @(posedge)\n  end // fcClear\n"]

def writers (hw eager : Bool) :=
  let push : Bytes := if hw then "_GEN_0" else "do_enq"
  let pop : Bytes := if hw then "_GEN" else if eager then "~empty" else "do_deq"
  join [writer hw "enq_ptr_value" push "enq_ptr_value - 1'h1",
        writer hw "deq_ptr_value" pop "deq_ptr_value - 1'h1",
        writer hw "maybe_full" (join [push," != ",pop]) push]

def flavors : List (String × List String) :=
  [("s4k4z4c",["A","D","B","C","E"]),("s3k4z4c",["A","D","B","C"]),("s1k4z4u",["A","D"])]

def seqText (hw : Bool) :=
  lines flavors fun (s,tags) => lines tags fun t =>
    join ["module Queue2_TLBundle",t,"_a32d128",s,"(\n",writers hw (s == "s1k4z4u" && t == "D")]

def fields (q : Channels.Queue) : List Bytes :=
  if q.bits == 4 then ["sink"] else
    (["opcode","param","size","source"] ++
    (if q.bits == 147 then ["sink","denied"] else if q.bits == 175 then ["address"]
    else ["address","mask"]) ++ ["data","corrupt"]).map Bytes.str

def dataPort (hw : Bool) (q : Channels.Queue) :=
  join ["module ",queueName q,"(\n",
    "    .W0_addr (enq_ptr_value),\n    .W0_en   (", if hw then "_GEN_0" else "do_enq",
    "),\n    .W0_clk  (clock),\n    .W0_data",
    if q.bits == 4 then " (io_enq_bits_sink)\n" else
      lines ((fields q).zipIdx) fun (name,i) => join [if i == 0 then "\n      ({" else "        ",
        "io_enq_bits_",name,if name == ("corrupt" : Bytes) then "})\n" else ",\n"],
    "  );\n"]

def connections (q : Channels.Queue) :=
  let inbound := q.indices.isEmpty
  let pad := if q.bits == 4 then 17 else 20
  let pins := fun (enq : Bool) (signal : Bytes) =>
    pinLine (join [if enq then "io_enq_" else "io_deq_",signal]) pad
      (join [if enq == inbound then "auto_out_" else "auto_in_",q.ch,"_",signal]) false
  join ["  ",queueName q," node",if inbound then "In" else "Out","_",q.ch,"_q (\n",
    "    .fcClear (fcClear),\n",pinLine "clock" pad "clock" false,pinLine "reset" pad "reset" false,
    pins true "valid",lines (fields q) (fun name => pins true (join ["bits_",name])),
    pins false "ready"]

def buffer :=
  join [lines [qa,qd,qb,qc,qe] connections,
    "  TLBuffer_a32d128s4k4z4c buffer (\n    .fcClear (fcClear),\n",
    pinLine "clock" 24 "clock" false,pinLine "reset" 24 "fcReset" false]

def controlHW : Bytes :=
  join ["  wire            _GEN_10 = beatsLeft == 8'h0;\n",
    "  assign _GEN_6 = _GEN_10 & auto_anon_out_a_ready;\n",
    "  assign _GEN_5 = {auto_anon_in_1_a_valid, auto_anon_in_0_a_valid};\n",
    "  wire      [1:0] _GEN_11 = _GEN_5 & ~readys_mask;\n",
    "  wire      [3:0] _GEN_12 =\n",
    "    {1'h0, {_GEN_11, auto_anon_in_1_a_valid} | {1'h0, _GEN_11}} | {readys_mask, 2'h0};\n",
    "  assign _GEN_4 = ~(_GEN_12[3:2] & _GEN_12[1:0]);\n",
    "  assign _GEN_3 = _GEN_4[0] & auto_anon_in_0_a_valid;\n",
    "  assign _GEN_2 = _GEN_4[1] & auto_anon_in_1_a_valid;\n",
    "  assign _GEN_1 =\n",
    "    _GEN_10\n",
    "      ? auto_anon_in_0_a_valid | auto_anon_in_1_a_valid\n",
    "      : state_0 & auto_anon_in_0_a_valid | state_1 & auto_anon_in_1_a_valid;\n",
    "  assign _GEN_0 = _GEN_10 ? _GEN_3 : state_0;\n",
    "  assign _GEN = _GEN_10 ? _GEN_2 : state_1;\n",
    "  wire            _GEN_13 = auto_anon_out_d_bits_source == 4'h8;\n"]

def controlRef : Bytes :=
  join ["  wire            requestDOI_0_1 = auto_anon_out_d_bits_source == 4'h8;\n",
    "  var logic [7:0] beatsLeft;\n",
    "  wire            idle = beatsLeft == 8'h0;\n",
    "  wire            latch = idle & auto_anon_out_a_ready;\n",
    "  wire      [1:0] readys_valid = {auto_anon_in_1_a_valid, auto_anon_in_0_a_valid};\n",
    "  var logic [1:0] readys_mask;\n",
    "  wire      [1:0] _readys_filter_T = ~readys_mask;\n",
    "  wire      [1:0] _readys_filter_T_1 = readys_valid & _readys_filter_T;\n",
    "  wire      [3:0] readys_unready =\n",
    "    {1'h0,\n",
    "     auto_anon_in_1_a_valid & _readys_filter_T[1],\n",
    "     {_readys_filter_T_1[0], auto_anon_in_1_a_valid} | _readys_filter_T_1}\n",
    "    | {readys_mask, 2'h0};\n",
    "  wire      [1:0] readys_readys = ~(readys_unready[3:2] & readys_unready[1:0]);\n",
    "  wire            winner_0 = readys_readys[0] & auto_anon_in_0_a_valid;\n",
    "  wire            winner_1 = readys_readys[1] & auto_anon_in_1_a_valid;\n",
    "  wire            _GEN = ~winner_0 | ~winner_1;\n",
    "  wire            _out_0_a_valid_T = auto_anon_in_0_a_valid | auto_anon_in_1_a_valid;\n",
    "  var logic       state_0;\n",
    "  var logic       state_1;\n",
    "  wire            muxState_0 = idle ? winner_0 : state_0;\n",
    "  wire            muxState_1 = idle ? winner_1 : state_1;\n",
    "  wire            out_0_a_valid =\n",
    "    idle\n",
    "      ? _out_0_a_valid_T\n",
    "      : state_0 & auto_anon_in_0_a_valid | state_1 & auto_anon_in_1_a_valid;\n"]

def crossbar (hw : Bool) :=
  let left : Bytes := if hw then "_GEN_0" else "muxState_0"
  let right : Bytes := if hw then "_GEN" else "muxState_1"
  let arm := fun (field : Bytes) (primary : Bool) =>
    let inp := join ["auto_anon_in_",if primary then "0" else "1","_a_bits_",field]
    if field == ("source" : Bytes) then join ["{",if primary then "1'h0" else "3'h4",", ",inp,"}"] else inp
  let widths : List Nat := [3,3,4,4,32,16,128]
  join ["  assign auto_anon_out_a_valid = ",if hw then "_GEN_1" else "out_0_a_valid",";\n",
    lines ((fields qa).zip widths) fun (field,w) =>
      let zero := join [" : ",Bytes.dec w,"'h0)"]
      join ["  assign auto_anon_out_a_bits_",field," =\n    (",left," ? ",arm field true,zero,
        "\n    | (",right," ? ",arm field false,zero,";\n"],
    "  assign auto_anon_out_a_bits_corrupt =\n    ",left," & auto_anon_in_0_a_bits_corrupt | ",
    right,if hw then " " else "\n    ","& auto_anon_in_1_a_bits_corrupt;\n",
    "  assign auto_anon_out_b_ready =\n    ~(auto_anon_out_b_bits_source[3]) & auto_anon_in_0_b_ready;\n",
    lines (("valid" : Bytes) :: (fields qc).map (fun x => join ["bits_",x])) fun s =>
      let data := join ["auto_anon_in_0_c_",s]
      join ["  assign auto_anon_out_c_",s," = ",
        if s == ("bits_source" : Bytes) then join ["{1'h0, ",data,"}"] else data,";\n"],
    "  assign auto_anon_out_d_ready =\n    ~(auto_anon_out_d_bits_source[3]) & auto_anon_in_0_d_ready | ",
    if hw then "_GEN_13" else "requestDOI_0_1","\n    & auto_anon_in_1_d_ready;\n",
    "  assign auto_anon_out_e_valid = auto_anon_in_0_e_valid;\n",
    "  assign auto_anon_out_e_bits_sink = auto_anon_in_0_e_bits_sink;\n"]

end

structure Text where
  clocked : Bytes
  writes : Bytes
  links : Bytes
  control : Bytes
  outputs : Bytes

meta section
open Lean Elab Command

def capture (id : Name) (path : String) (hw : Bool) : CommandElabM Unit := do
  let bytes ← IO.FS.readBinFile path
  let some s := String.fromUTF8? bytes | throwError "expected UTF-8"
  let mods := (s.splitOn "\nmodule ").drop 1
  let body := fun (n : String) => do
    let [m] := mods.filter (·.startsWith (n ++ "(\n")) | throwError "module {n}"
    pure (("module " ++ (m.splitOn "\nendmodule").head!).splitOn "\n")
  let rows := fun (ls : List String) (first : String) (last : String) => do
    let [i] := ls.zipIdx.filter (·.1.startsWith first) | throwError "start {first}"
    let rest := ls.drop i.2
    let j := rest.findIdx (·.startsWith last)
    unless j < rest.length do throwError "end {last}"
    pure (rest.take (j+1))
  let mut clocks := []
  let mut writes := []
  for (suffix,tags) in [("s4k4z4c",["A","D","B","C","E"]),("s3k4z4c",["A","D","B","C"]),("s1k4z4u",["A","D"])] do
    for tag in tags do
      let ls ← body ("Queue2_TLBundle" ++ tag ++ "_a32d128" ++ suffix)
      let mut inBlock := false
      clocks := clocks ++ [ls.head!]
      for l in ls do
        if l.startsWith "  always" then inBlock := true
        if inBlock then clocks := clocks ++ [l]
        if l.startsWith "  end // fcClear" then inBlock := false
      if suffix == "s4k4z4c" then
        writes := writes ++ [ls.head!] ++ (← rows ls "    .W0_addr" "  );")
  let buf ← body "TLBuffer_a32d128s4k4z4c"
  let top ← body "BoomTile"
  let pins := buf.filter fun l => ["  Queue2_", "    .fcClear ", "    .clock ", "    .reset ",
    "    .io_enq_valid ", "    .io_enq_bits_", "    .io_deq_ready "].any (fun p => l.startsWith p)
  let reset ← rows top "  TLBuffer_a32d128s4k4z4c buffer (" "    .reset "
  let x ← body "TLXbar_MasterXbar_BoomTile_i2_o1_a32d128s4k4z4c"
  let g ← if hw then rows x "  wire            _GEN_10 " "  wire            _GEN_13 "
    else do
      let a ← rows x "  wire            requestDOI_0_1 " "  wire            _out_0_a_valid_T "
      let b ← rows x "  var logic       state_0;" "      : state_0 &"
      pure (a ++ b)
  let outs ← rows x "  assign auto_anon_out_a_valid " "  assign auto_anon_out_e_bits_sink "
  let pack := fun (ls : List String) =>
    let data := ((String.intercalate "\n" ls ++ "\n").toUTF8).data
    mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit data.size)
      (mkRawNatLit (data.foldr (fun c n => c.toNat + 256*n) 0))
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], hints := .regular 1, safety := .safe,
    type := mkConst ``Text,
    value := mkAppN (mkConst ``Text.mk) (#[clocks,writes,pins ++ reset,g,outs].map pack) }
end

run_cmd capture `CIRCTSSA.Shell.FIFO.rawHW "hw.BoomTile.sv" true
run_cmd capture `CIRCTSSA.Shell.FIFO.rawRef "firrtl.BoomTile.sv" false

noncomputable def matchesText (hw : Bool) (t : Text) :=
  decide (t.clocked = seqText hw ∧ t.writes = lines [qa,qd,qb,qc,qe] (dataPort hw) ∧
    t.links = buffer ∧ t.control = (if hw then controlHW else controlRef) ∧ t.outputs = crossbar hw)

theorem capturedHW : matchesText true rawHW = true := by
  rw [matchesText,decide_eq_true_eq]
  repeat' apply And.intro
  all_goals decide +kernel

theorem capturedRef : matchesText false rawRef = true := by
  rw [matchesText,decide_eq_true_eq]
  repeat' apply And.intro
  all_goals decide +kernel

end CIRCTSSA.Shell.FIFO
