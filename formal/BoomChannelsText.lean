import Lean.Elab.Command
import BoomSource
meta import Lean.Elab.Command
meta import Init

/- Output cones only. The reader below selects complete lines inside unique
   modules and instances, preserving indentation, separators and newlines.
   The kernel checks their bytes against these grammars. No memory contents,
   queue transitions or internal crossbar inputs are inferred by the reader. -/
namespace CIRCTSSA.Shell.Channels
open BoomSRAM (Bytes lines join)
open BoomSRAM.Bytes (dec)
set_option maxRecDepth 48000
set_option maxHeartbeats 25000000

-- Sorted by tile ABI name, not physical concatenation order.
def layout : List (String × Nat × Nat) := [
  ("a_bits_address",145,32), ("a_bits_corrupt",0,1), ("a_bits_data",1,128),
  ("a_bits_mask",129,16), ("a_bits_opcode",188,3), ("a_bits_param",185,3),
  ("a_bits_size",181,4), ("a_bits_source",177,4),
  ("c_bits_address",129,32), ("c_bits_corrupt",0,1), ("c_bits_data",1,128),
  ("c_bits_opcode",172,3), ("c_bits_param",169,3), ("c_bits_size",165,4),
  ("c_bits_source",161,4), ("e_bits_sink",0,4)]

structure Queue where
  tag : String
  ch : String
  bits : Nat
  indices : List Nat

-- Physical pin order. B and D have only an enqueue-ready tile output.
def qa : Queue := ⟨"A","a",191,[4,5,6,7,0,3,2,1]⟩
def qb : Queue := ⟨"B","b",190,[]⟩
def qc : Queue := ⟨"C","c",175,[11,12,13,14,8,10,9]⟩
def qd : Queue := ⟨"D","d",147,[]⟩
def qe : Queue := ⟨"E","e",4,[15]⟩
def queues := [qa,qb,qc,qd,qe]

noncomputable section
-- Wire suffix after the two ASCII bytes "a_", "c_" or "e_".
def suffix (name : String) : Bytes :=
  let b := Bytes.str name
  ⟨b.size-2,b.data >>> 16⟩

def pins (q : Queue) : List Bytes :=
  if q.indices.isEmpty then ["ready"] else
    "valid" :: q.indices.map (fun i => suffix (layout[i]!).1)

def spaces (n : Nat) := join (List.replicate n (" " : Bytes))

def pinLine (port : Bytes) (size : Nat) (net : Bytes) (last : Bool) :=
  join ["    .",port, spaces (size-port.size), "(",net,if last then ")\n" else "),\n"]

def ramRead (q : Queue) :=
  let bus := Source.width q.bits
  let scalar := if q.bits == 4 then ("  input        " : Bytes) else "  input          "
  join ["module ram_2x", dec q.bits, "(\n",
    scalar,"R0_addr,\n",scalar,"R0_en,\n",scalar,"R0_clk,\n",
    "  output ",bus," R0_data,\n",
    "  var logic ",bus," Memory[0:1];\n  var logic [1:0] fcValid_0;\n",
    "  assign R0_data = R0_en ? (Memory[R0_addr] & {{",dec q.bits,
    "{fcValid_0[R0_addr]}}}) : ",dec q.bits,"'bx;\n"]

def queueName (q : Queue) := join ["Queue2_TLBundle",q.tag,"_a32d128s4k4z4c"]

def selectLine (i : Nat) :=
  let (name,lo,w) := layout[i]!
  join ["  assign io_deq_", suffix name, " = _ram_ext_R0_data[",
    if w == 1 then dec lo else join [dec (lo+w-1),":",dec lo],"];\n"]

def queueText (hw : Bool) (q : Queue) :=
  let wire := if q.bits == 4 then ("  wire      " : Bytes) else "  wire              "
  let control := if hw then join [
    wire,"_GEN_1 = enq_ptr_value == deq_ptr_value;\n",
    wire,"_GEN_2 = _GEN_1 & maybe_full;\n",
    "  assign _GEN_0 = ~_GEN_2 & io_enq_valid;\n",
    wire,"_GEN_3 = _GEN_1 & ~maybe_full;\n",
    "  assign _GEN = io_deq_ready & ~_GEN_3;\n"]
  else join [
    wire,"ptr_match = enq_ptr_value == deq_ptr_value;\n",
    wire,"empty = ptr_match & ~maybe_full;\n",
    wire,"full = ptr_match & maybe_full;\n",
    wire,"do_enq = ~full & io_enq_valid;\n",
    wire,"do_deq = io_deq_ready & ~empty;\n"]
  let pad := if q.bits == 4 then 6 else 8
  let one := join ["  output ",spaces pad]
  let regDecl := join ["  var logic ",spaces (if q.bits == 4 then 0 else 8)]
  let bus := Source.width q.bits
  join ["module ",queueName q,"(\n",
    one,"io_enq_ready,\n", one,"io_deq_valid,\n",
    lines q.indices (fun i =>
      let (n,_,w) := layout[i]!
      let wd := Source.width w
      join ["  output ",wd,spaces (pad-wd.size),"io_deq_",suffix n,
        if !hw && (w == 1 || q.bits == 4) then "\n" else ",\n"]),
    if q.bits == 4 then "" else join ["  wire      ",bus," _ram_ext_R0_data;\n"],
    regDecl,"enq_ptr_value;\n",regDecl,"deq_ptr_value;\n",regDecl,"maybe_full;\n",
    control,
    "  ram_2x",dec q.bits," ram_ext (\n",
    "    .fcClear (fcClear),\n    .R0_addr (deq_ptr_value),\n    .R0_en   (1'h1),\n",
    "    .R0_clk  (clock),\n    .R0_data (",
    if q.bits == 4 then "io_deq_bits_sink" else "_ram_ext_R0_data", "),\n",
    "  assign io_enq_ready = ~", if hw then "_GEN_2" else "full", ";\n",
    "  assign io_deq_valid = ~", if hw then "_GEN_3" else "empty", ";\n",
    if q.bits == 4 then "" else lines q.indices selectLine]

-- Track widths across the queue wrapper, including the native-only
-- second buffer and the intermediate wires in BoomTile.
def declarations (kind net : Bytes) :=
  lines queues fun q =>
    let widths := 1 :: q.indices.map fun i => (layout[i]!).2.2
    lines ((pins q).zip widths) fun (s,n) =>
      let w := Source.width n
      join [kind,w,spaces (8-w.size),net,q.ch,"_",s,
        if kind == ("  wire " : Bytes) then ";\n"
        else if q.bits == 4 && n == 4 && kind == ("  output " : Bytes) then "\n"
        else ",\n"]

def bufferText (hw : Bool) :=
  join ["module TLBuffer_a32d128s4k4z4c(\n", declarations "  output " "auto_out_",
    lines [qa,qd,qb,qc,qe] fun q =>
    join ["  ",queueName q," node",if q.indices.isEmpty then "In" else "Out", "_",q.ch,"_q (\n",
      lines (pins q) fun s =>
        pinLine (join [if q.indices.isEmpty then "io_enq_" else "io_deq_",s])
          (if q.bits == 4 then 17 else 20) (join ["auto_out_",q.ch,"_",s])
          (!hw && (s == ("bits_corrupt" : Bytes) || s == ("bits_sink" : Bytes)))]]

def outgoing (f : Bytes → Bytes) :=
  lines queues fun q => lines (pins q) fun s => f (join [q.ch,"_",s])

def bypassText :=
  join ["module TLBuffer_a32d128s4k4z4c_1(\n",
    declarations "  input  " "auto_in_", declarations "  output " "auto_out_",
    outgoing fun p =>
    join ["  assign auto_out_",p," = auto_in_",p,";\n"]]

def tileText (hw : Bool) :=
  let external := outgoing fun p =>
    pinLine (join ["auto_out_",p]) 24 (join ["fc_auto_buffer_out_",p]) (p == ("e_bits_sink" : Bytes))
  join ["module BoomTile(\n",
    if hw then declarations "  wire " "_buffer_auto_out_" else "",
    "  TLBuffer_a32d128s4k4z4c buffer (\n",
    if hw then join [
      outgoing (fun p => pinLine (join ["auto_out_",p]) 24 (join ["_buffer_auto_out_",p])
        (p == ("e_bits_sink" : Bytes))),
      "  TLBuffer_a32d128s4k4z4c_1 buffer_3 (\n",
      outgoing (fun p => pinLine (join ["auto_in_",p]) 24 (join ["_buffer_auto_out_",p]) false)]
    else "",external]

-- Connect each data slice and each one-bit handshake to the ABI used
-- by the 64-hart wiring proof, including its exact sorted position.
def outputABI : List (Bytes × Nat) :=
  let data := layout.map fun (name,_,w) => (join ["auto_buffer_out_",name],w)
  data.take 8 ++ [(Bytes.str "auto_buffer_out_a_valid",1), (Bytes.str "auto_buffer_out_b_ready",1)] ++
  (data.drop 8).take 7 ++ [(Bytes.str "auto_buffer_out_c_valid",1), (Bytes.str "auto_buffer_out_d_ready",1)] ++
  data.drop 15 ++ [(Bytes.str "auto_buffer_out_e_valid",1)]

def selectorsOK : Bool :=
  queues.all fun q => q.indices.all fun i =>
    let (name,lo,w) := layout[i]!
    Bytes.str name == join [q.ch,"_",suffix name] && 0 < w && lo+w ≤ q.bits &&
      (q.bits != 4 || (lo == 0 && w == 4))
end

structure Text where
  banks : Bytes
  fifos : Bytes
  buffer : Bytes
  bypass : Bytes
  tile : Bytes

meta section
open Lean Elab Command

-- Spans are selected from the input bytes. No signal values, offsets,
-- widths, expressions or connections are supplied by the metaprogram.
def capture (id : Name) (file : String) : CommandElabM Unit := do
  let bytes ← IO.FS.readBinFile file
  let some src := String.fromUTF8? bytes | throwError "non-UTF8 source"
  let chunks := src.splitOn "\nmodule "
  let mut cursor := chunks.head!.utf8ByteSize + 1
  let mut starts := #[]
  for chunk in chunks.tail! do
    starts := starts.push (chunk,cursor)
    cursor := cursor + 7 + chunk.utf8ByteSize + 1
  let getModule := fun (name : String) => do
    let [(body,start)] := starts.toList.filter (·.1.startsWith (name ++ "(\n"))
      | throwError "expected unique module {name}"
    let [m,_] := body.splitOn "\nendmodule\n" | throwError "unterminated module {name}"
    let mut offset := start
    let mut rows := #[]
    for line in ("module " ++ m).splitOn "\n" do
      rows := rows.push (line,offset)
      offset := offset + line.utf8ByteSize + 1
    return rows.toList
  -- Strings locate the rows only. Include the original newline byte in
  -- each span, and never regenerate whitespace or any textual token.
  let take := fun (rows : List (String × Nat)) (pred : String → Bool) =>
    rows.foldl (init := ByteArray.empty) fun out (line,offset) =>
      if pred line then out ++ bytes.extract offset (offset + line.utf8ByteSize + 1)
      else out
  let mut banks := ByteArray.empty
  let mut fifos := ByteArray.empty
  for (q,w) in [("A","191"),("B","190"),("C","175"),("D","147"),("E","4")] do
    banks := banks ++ take (← getModule ("ram_2x" ++ w)) fun s =>
      s.startsWith "module " || s.startsWith "  assign R0_data" ||
      s.startsWith "  var logic " || (s.startsWith "  input " && s.contains " R0_") ||
      s.startsWith "  output "
    fifos := fifos ++ take (← getModule ("Queue2_TLBundle" ++ q ++ "_a32d128s4k4z4c")) fun s =>
      s.startsWith "module " || s.startsWith "  var logic " ||
      (s.startsWith "  wire " && (s.contains " = " || s.contains "_ram_ext_R0_data")) ||
      (s.startsWith "  output " && (s.contains " io_enq_ready" || s.contains " io_deq_valid" ||
        (q != "B" && q != "D" && s.contains " io_deq_bits_"))) ||
      s.startsWith "  assign _GEN" || s.startsWith "  ram_" ||
      s.startsWith "    .fcClear" || s.startsWith "    .R0_" ||
      s.startsWith "  assign io_enq_ready" || s.startsWith "  assign io_deq_valid" ||
      (q != "B" && q != "D" && s.startsWith "  assign io_deq_bits_")
  let buffer := take (← getModule "TLBuffer_a32d128s4k4z4c") fun s =>
    s.startsWith "module " || s.startsWith "  Queue2_" ||
    (s.startsWith "  output " && s.contains " auto_out_") ||
    s.startsWith "    .io_deq_valid" && s.contains "(auto_out_" ||
    s.startsWith "    .io_deq_bits_" && s.contains "(auto_out_" ||
    s.startsWith "    .io_enq_ready" && s.contains "(auto_out_"
  let hasBridge := starts.any (·.1.startsWith "TLBuffer_a32d128s4k4z4c_1(\n")
  let bypass ← if hasBridge then do
    pure (take (← getModule "TLBuffer_a32d128s4k4z4c_1") fun s =>
      s.startsWith "module " || s.startsWith "  assign auto_out_" ||
      (s.startsWith "  input " && s.contains " auto_in_") ||
      (s.startsWith "  output " && s.contains " auto_out_"))
    else pure ByteArray.empty
  let top ← getModule "BoomTile"
  let mut tile := take top fun s =>
    s.startsWith "module " || (s.startsWith "  wire " && s.contains " _buffer_auto_out_")
  for inst in (if hasBridge then ["buffer","buffer_3"] else ["buffer"]) do
    let [start] := top.filter (·.1.endsWith (" " ++ inst ++ " ("))
      | throwError "missing or duplicate instance {inst}"
    let rows := (top.dropWhile (· != start)).takeWhile (·.1 != "  );")
    tile := tile ++ take rows fun s =>
      s == start.1 || (s.startsWith "    .auto_" &&
        (s.contains "(_buffer_auto_out_" || s.contains "(fc_auto_buffer_out_"))
  let pack := fun (s : ByteArray) =>
    let a := s.data
    mkApp2 (mkConst ``Bytes.mk) (mkRawNatLit a.size)
      (mkRawNatLit (a.foldr (fun c n => c.toNat + n * 256) 0))
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := mkConst ``Text, hints := .regular 1, safety := .safe,
    value := mkAppN (mkConst ``Text.mk) (#[banks,fifos,buffer,bypass,tile].map pack) }
end

run_cmd capture `CIRCTSSA.Shell.Channels.rawHW "hw.BoomTile.sv"
run_cmd capture `CIRCTSSA.Shell.Channels.rawRef "firrtl.BoomTile.sv"

def Certified : Prop :=
  selectorsOK = true ∧
  outputABI = (BoomSoC.Wiring.transmit.map fun (n,w) => (Bytes.str n,w)) ∧
  rawHW.banks = lines queues ramRead ∧ rawRef.banks = rawHW.banks ∧
  rawHW.fifos = lines queues (queueText true) ∧ rawRef.fifos = lines queues (queueText false) ∧
  rawHW.buffer = bufferText true ∧ rawRef.buffer = bufferText false ∧
  rawHW.bypass = bypassText ∧ rawRef.bypass = ("" : Bytes) ∧
  rawHW.tile = tileText true ∧ rawRef.tile = tileText false

theorem checked : Certified := by
  unfold Certified
  repeat' apply And.intro
  all_goals decide +kernel
end CIRCTSSA.Shell.Channels
