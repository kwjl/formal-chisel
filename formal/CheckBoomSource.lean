import Lean

/-!
Independent structural check on the generated synchronous-clear BoomTile.sv
dialect. This is an executable source check, not a proof of a SystemVerilog
parser or the combinational RHSs. It is intentionally specific to the
generator layout. Unsupported module items and event controls are errors.
The synthesis view ignores simulation-only prints and gives the audited
plusarg_reader its specified constant default.
-/
open Lean Std
namespace BoomSource

abbrev Names := HashSet String
abbrev Widths := HashMap String Nat

def ident (s : String) : Bool :=
  !s.isEmpty && !s.front.isDigit && s.toList.all (fun c => c.isAlphanum || c == '_')

def trim (s : String) := s.trimAscii.toString
def drop (s : String) (n : Nat) := (s.drop n).toString
def pop (s : String) (n := 1) := (s.dropEnd n).toString

def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"bad width {s}")
  return n

def decl (text : String) : IO (String × Nat) := do
  let s := trim text
  if s.startsWith "[" then
    let [msb, rhs] := (drop s 1).splitOn ":0]" | throw (IO.userError s!"bad vector {s}")
    return (trim rhs, (← number msb) + 1)
  return (s, 1)

def clockPin (s : String) := s == "clock" || s == "io_ungated_clock" || s.endsWith "_clk"

structure Child where
  kind : String
  name : String
  pins : HashMap String String := {}
  clocks : Nat := 0

structure Stats where
  instances : Nat := 0
  cleared : Nat := 0
  starts : Nat := 0
  assertions : Nat := 0
  banks : Nat := 0
  lanes : Nat := 0
  ports : Nat := 0
  clocks : Nat := 0
  plusargs : Nat := 0
  normalWrites : Nat := 0
  maskedOutputs : Nat := 0
  deriving Inhabited, ToJson

structure Definition where
  name : String
  pins : Widths := {}
  outputs : Names := {}
  inputs : Names := {}
  controls : Names := {}
  state : Widths := {}
  written : Names := {}
  wires : Names := {}
  targets : Names := {}
  children : Array Child := #[]
  seen : Names := {}
  start : Bool := false
  clearWire : Bool := false
  resetWire : Bool := false
  depth : Nat := 0
  reads : Array String := #[]
  writes : Array (String × String) := #[]
  sets : Array (String × String) := #[]
  stats : Stats := {}

def row (lines : Array String) (i : Nat) : String := lines[i]?.getD "<eof>"

def child (ls : Array String) (i : Nat) : IO (Child × Nat) := do
  let text := trim (row ls i)
  let [kind, name, close] := text.splitOn " " | throw (IO.userError s!"unexpected module item {text}")
  require (ident kind && ident name && (close == "(" || close == "();")) s!"bad instance {text}"
  let mut c : Child := ⟨kind, name, {}, 0⟩
  let mut j := i+1
  if close == "();" then return (c,j)
  while j < ls.size && row ls j != "  );" do
    let l := row ls j
    if l.startsWith "    ." then
      let pin := ((l.drop 5).takeWhile (fun x => x != ' ')).toString
      let actual := trim (drop l (5+pin.length))
      require (ident pin && !c.pins.contains pin && !actual.contains '.' && !actual.contains ';')
        s!"duplicate or bad pin {text}: {l}"
      if pin == "fcClear" || clockPin pin then
        let expected := if pin == "fcClear" then "(fcClear)" else "(clock)"
        require (actual == expected || actual == expected ++ ",") s!"control connection {text}: {l}"
      let rhs := if actual.endsWith "," then pop actual else actual
      c := { c with pins := c.pins.insert pin rhs, clocks := c.clocks + (clockPin pin).toNat }
    else
      require (l.startsWith "     " && !l.contains ';' && !l.contains ".") s!"bad connection {text}: {l}"
    j := j+1
  require (j < ls.size) s!"unterminated instance {text}"
  return (c,j+1)

def record (d : Definition) (key : String) : IO Definition := do
  require (ident key && d.state.contains key && !d.written.contains key)
    s!"{d.name}: undeclared or duplicate register driver {key}"
  return { d with written := d.written.insert key }

def edge (d : Definition) (ls : Array String) (i : Nat) : IO (Definition × Nat) := do
  let h := trim (row ls i)
  let [op, rest] := h.splitOn " @(posedge " | throw (IO.userError s!"bad event {h}")
  let block := rest.endsWith ") begin"
  let clk := pop rest (if block then 7 else 1)
  require ((op == "always" || op == "always_ff") && (block || rest.endsWith ")") &&
    d.controls.contains clk && clockPin clk) s!"{d.name}: unexpected clock {h}"
  let mut j := i+1
  let first := trim (row ls j)
  let mut m := d
  if !block then
    if first == "fcStart <= reset;" then
      require (d.name == "BoomTile" && clk == "clock" && d.state["fcStart"]? == some 1)
        s!"bad startup flop in {d.name}"
      m ← record m "fcStart"
      return ({m with start := true, stats.starts := m.stats.starts + 1},j+1)
    let [key, rhs] := first.splitOn " <= fcClear ? '0 : ("
      | throw (IO.userError s!"{d.name}: missing ternary clear {first}")
    require (rhs.endsWith ");" && !(pop rhs).contains ';') s!"unexpected ternary {first}"
    m ← record m key
    return ({m with stats.cleared := m.stats.cleared + 1, stats.normalWrites := m.stats.normalWrites+1},j+1)

  let cleared := first == "if (fcClear) begin"
  let ram := !cleared && d.depth > 0
  let mut keys : Names := {}
  if cleared then
    j := j+1
    while (row ls j).endsWith " <= '0;" do
      let key := trim (pop (row ls j) 7)
      m ← record m key
      keys := keys.insert key
      j := j+1
    let mode := row ls j
    require (!keys.isEmpty && (mode == "    end else begin" || mode == "    end else"))
      s!"{m.name}: malformed clear {mode}"
    j := j+1
    m := {m with stats.cleared := m.stats.cleared + 1}
  else if ram then
    require (clk == "RW0_clk" || clk == "W0_clk") s!"{m.name}: unrecognized memory clock"
    m ← record m "Memory"
    keys := keys.insert "Memory"
    m := {m with stats.banks := m.stats.banks + 1}
  let mut assigned : Names := {}
  let mut assertion := false
  let mut levels := if cleared && row ls (j-1) == "    end else begin" then 2 else 1
  while j < ls.size && levels != 0 do
    let raw := row ls j
    let t := trim raw
    if t.contains ';' then
      require (t.endsWith ";" && !(pop t).contains ';' && (cleared || ram || (t.contains ": assert(" || t.startsWith "assert(")))
        s!"{m.name}: unexpected statement {raw}"
    require (raw.startsWith "  " && (!t.contains '@' || t.startsWith "end //") && !t.contains '`' && !t.contains "/*")
      s!"{m.name}: unrecognized block syntax {raw}"
    if t == "end" || t.startsWith "end //" then levels := levels-1
    else if t == "begin" || t.endsWith " begin" then levels := levels+1
    else if (t.contains ": assert(" || t.startsWith "assert(") then
      require (!cleared && !ram && t.endsWith ");") s!"{m.name}: mixed assertions and state"
      assertion := true
    else if t.contains " <=" then
      let lhs := ((t.takeWhile (fun c => c != ' '))).toString
      let key := (lhs.takeWhile (fun c => c != '[')).toString
      if (ram && t.startsWith "Memory[") || (t.startsWith (lhs ++ " <=") && ident key) then
        require (keys.contains key && (lhs == key || key == "Memory" || key.startsWith "fcValid_"))
          s!"{m.name}: write outside clear group: {t}"
        if key == "Memory" || key.startsWith "fcValid_" then
          let pair := (trim (row ls (j-1)), t)
          if key == "Memory" then m := {m with writes := m.writes.push pair}
          else m := {m with sets := m.sets.push pair}
        m := {m with stats.normalWrites := m.stats.normalWrites+1}
        assigned := assigned.insert key
    j := j+1
  require (levels == 0 && assigned.size == keys.size && (cleared || ram || assertion))
    s!"{d.name}: uncovered event {h} at {first}"
  if assertion then m := {m with stats.assertions := m.stats.assertions + 1}
  return (m, j)

def masks (m : Definition) : IO Unit := do
  if m.depth == 0 then
    require (m.reads.isEmpty && m.stats.lanes == 0) s!"{m.name}: unexpected SRAM control"
    return
  let lanes := m.stats.lanes
  let width := m.state.getD "Memory" 0 / m.depth
  require (m.stats.banks == 1 && !m.reads.isEmpty && lanes > 0 && width % lanes == 0 &&
    m.outputs.size == m.reads.size && m.children.isEmpty)
    s!"{m.name}: unsupported memory geometry"
  for i in [:lanes] do
    require (m.state["fcValid_" ++ toString i]? == some m.depth) s!"{m.name}: invalid bitmap"
  -- Reconstruct each lane's physical data and valid-bit writes from the
  -- write ports. Their enables and addresses must be identical. Check
  -- source order as well, including multi-port register files.
  let rw := m.pins.contains "RW0_addr"
  let n := width / lanes
  let mut p := 0
  let mut count := 0
  while m.pins.contains ((if rw then "RW" else "W") ++ toString p ++ "_addr") do
    let port := (if rw then "RW" else "W") ++ toString p
    let addr := "[" ++ port ++ "_addr]"
    let data := port ++ (if rw then "_wdata" else "_data")
    require (m.pins[data]? == some width && m.controls.contains (port ++ "_clk"))
      s!"{m.name}: missing memory port"
    for lane in [:lanes] do
      let mask := if lanes == 1 then "" else
        " & " ++ port ++ (if rw then "_wmask[" else "_mask[") ++ toString lane ++ "]"
      let test := "if (" ++ port ++ "_en" ++ mask ++ (if rw then " & " ++ port ++ "_wmode" else "") ++ ")"
      let start := n*lane
      let part := if lanes == 1 then "" else
        "[32'h" ++ (String.ofList (Nat.toDigits 16 start)).toUpper ++ " +: " ++ toString n ++ "]"
      let slice := if lanes == 1 then "" else if n == 1 then "[" ++ toString start ++ "]" else "[" ++ toString (start+n-1) ++ ":" ++ toString start ++ "]"
      let wr := "Memory" ++ addr ++ part ++ " <= " ++ data ++ slice ++ ";"
      let set := "fcValid_" ++ toString lane ++ addr ++ " <= 1'b1;"
      require (m.writes[count]? == some (test, wr) && m.sets[count]? == some (test, set))
        s!"{m.name}: write mismatch {test} {wr} {set}, found {m.writes[count]?} and {m.sets[count]?}"
      count := count+1
    p := p+1
  require (count > 0 && count == m.writes.size && count == m.sets.size) s!"{m.name}: write count"
  for l in m.reads do
    let [lhs, rhs] := l.splitOn " ? (Memory[" | throw (IO.userError s!"unmasked SRAM read {l}")
    let ix := (rhs.takeWhile (· != ']')).toString
    let port := (ix.takeWhile (· != '_')).toString
    let valid := (ix == "_RW0_raddr_d0" && lhs == "assign RW0_rdata = _RW0_ren_d0 & ~_RW0_rmode_d0") ||
      (ix == "_R0_addr_d0" && lhs == "assign R0_data = _R0_en_d0") ||
      (ix == port ++ "_addr" && m.inputs.contains ix && lhs == "assign " ++ port ++ "_data = " ++ port ++ "_en")
    require valid s!"invalid SRAM address {l}"
    let mut reps := #[]
    for i in [:lanes] do
      reps := reps.push ("{" ++ toString (width/lanes) ++ "{fcValid_" ++ toString (lanes-i-1) ++ "[" ++ ix ++ "]}}")
    require (rhs == ix ++ "] & {" ++ String.intercalate ", " reps.toList ++ "}) : " ++ toString width ++ "'bx;")
      s!"{m.name}: mismatched packed bitmap {l}"

def parse (ls : Array String) (i : Nat) : IO (Definition × Nat) := do
  let heading := drop (row ls i) 7
  let empty := heading.endsWith "();"
  let name := pop heading (if empty then 3 else 1)
  require (ident name && (empty || heading.endsWith "(")) s!"bad module {heading}"
  let mut m : Definition := { name }
  let mut j := i+1
  if !empty then
    while row ls j != ");" do
      let l := trim (row ls j)
      let inp := l.startsWith "input "
      require (inp || l.startsWith "output ") s!"{name}: bad port {l}"
      let (pin,w) ← decl (drop (if l.endsWith "," then pop l else l) (if inp then 6 else 7))
      require (ident pin && !m.pins.contains pin) s!"{name}: duplicate port {pin}"
      m := {m with pins := m.pins.insert pin w}
      if inp then m := {m with inputs := m.inputs.insert pin}
      else m := {m with outputs := m.outputs.insert pin}
      if clockPin pin || pin == "fcClear" || (name == "BoomTile" && pin == "reset") then
        require (inp && w == 1) s!"{name}: expected scalar control {pin}"
        m := {m with controls := m.controls.insert pin}
      j := j+1
    j := j+1
  while j < ls.size && row ls j != "endmodule" do
    let l := row ls j
    if l.isEmpty || l.startsWith "  //" then j := j+1
    else if l.startsWith "  var logic " && l.endsWith ";" then
      let (id,w) ← decl (drop (pop l) 12)
      let mut key := id
      let mut bits := w
      if id.startsWith "Memory[0:" && id.endsWith "]" then
        let depth := (← number (drop (pop id) 9)) + 1
        m := {m with depth}
        key := "Memory"
        bits := depth * w
      require (ident key && !m.state.contains key && !m.pins.contains key && !m.wires.contains key)
        s!"{name}: duplicate reg {key}"
      m := {m with state := m.state.insert key bits,
                   stats.lanes := m.stats.lanes + (key.startsWith "fcValid_").toNat}
      j := j+1
    else if l.startsWith "  always" then
      let (new, k) ← edge m ls j
      m := new
      j := k
    else if l == "  wire" || l.startsWith "  wire " || l.startsWith "  assign " then
      if l == "  wire fcClear = reset;" then
        require (name == "BoomTile" && !m.clearWire) "duplicate clear"
        m := {m with clearWire := true}
      if l == "  wire fcReset = reset | fcStart;" then
        require (name == "BoomTile" && !m.resetWire) "duplicate reset"
        m := {m with resetWire := true}
      if l.startsWith "  assign " then
        let key := ((l.drop 9).takeWhile (fun c => c != ' ' && c != '[')).toString
        require (ident key && !m.inputs.contains key && key != "fcClear" && key != "fcReset" &&
          !m.targets.contains key)
          s!"{name}: multiple control drivers {l}"
        if name == "BoomTile" && m.outputs.contains key then
          require (l == "  assign " ++ key ++ " = fcReset ? '0 : fc_" ++ key ++ ";") s!"unmasked top output {l}"
          m := {m with stats.maskedOutputs := m.stats.maskedOutputs+1}
        m := {m with targets := m.targets.insert key}
      else
        let declLine := if l == "  wire" || l.endsWith "]" && !l.contains '=' then
          l ++ " " ++ trim (row ls (j+1)) else l
        let rest := ((declLine.drop 6).dropWhile (fun c => c == ' ' || c == '[' || c == ']' || c == ':' || c.isDigit)).toString
        let key := (rest.takeWhile (fun c => c != ' ' && c != ';')).toString
        require (ident key && !m.wires.contains key && !m.pins.contains key && !m.state.contains key)
          s!"{name}: unexpected wire {declLine}"
        m := {m with wires := m.wires.insert key}
        if declLine.contains '=' then
          require (!m.targets.contains key) s!"{name}: duplicate wire driver {key}"
          m := {m with targets := m.targets.insert key}
      if l.contains "Memory[" then m := {m with reads := m.reads.push (trim l)}
      repeat
        let item := row ls j
        require (j < ls.size && !item.contains '@' && !item.contains '`' && !item.contains "/*" &&
          (item == l || (item.startsWith "    " && !item.contains "Memory["))) s!"{name}: unsupported item {item}"
        j := j+1
        if item.endsWith ";" then
          require (!(pop item).contains ';') s!"several statements {item}"
          break
        require (!item.contains ';') s!"unterminated assignment {item}"
    else if l == "  `ifndef SYNTHESIS" then
      j := j+1
      while j < ls.size && row ls j != "  `endif // not def SYNTHESIS" do
        require (!((trim (row ls j)).startsWith "`")) "unexpected directive in print block"
        j := j+1
      j := j+1
    else if l == "  plusarg_reader #(" then
      require (row ls (j+1) == "    .DEFAULT(13)," && row ls (j+2) == "    .FORMAT(\"boom_timeout=%d\")," &&
        row ls (j+3) == "    .WIDTH(5)" && row ls (j+4) == "  ) plusarg_reader (" &&
        (row ls (j+5) == "    .out (/* unused */)" || row ls (j+5) == "    .out (_plusarg_reader_out)") &&
        row ls (j+6) == "  );") "unexpected plusarg_reader instance"
      m := {m with stats.plusargs := m.stats.plusargs + 1}
      j := j+7
    else
      let (c,k) ← child ls j
      require (!m.seen.contains c.name) s!"{name}: duplicate instance {c.name}"
      m := {m with seen := m.seen.insert c.name, children := m.children.push c}
      j := k
  require (j < ls.size && m.state.size == m.written.size) s!"{name}: undriven registers or missing endmodule"
  for (key,_) in m.state do
    require (!m.targets.contains key) s!"{name}: continuous driver of {key}"
  if name == "BoomTile" then
    require (m.start && m.clearWire && m.resetWire && m.stats.maskedOutputs == m.outputs.size &&
      m.controls.contains "clock" &&
      m.controls.contains "reset" && !m.pins.contains "fcClear") "missing top reset wiring"
  else if !m.state.isEmpty || !m.children.isEmpty then
    require (m.controls.contains "fcClear") s!"{name}: missing clear port"
  masks m
  return (m,j+1)

def plusarg := "module plusarg_reader #(
   parameter FORMAT=\"borked=%d\",
   parameter WIDTH=1,
   parameter [WIDTH-1:0] DEFAULT=0
) (
   output [WIDTH-1:0] out
);

`ifdef SYNTHESIS
assign out = DEFAULT;
`else
reg [WIDTH-1:0] myplus;
assign out = myplus;

initial begin
   if (!$value$plusargs(FORMAT, myplus)) myplus = DEFAULT;
end
`endif

endmodule"

def prints := "`ifndef PRINTF_COND_
  `ifdef PRINTF_COND
    `define PRINTF_COND_ (`PRINTF_COND)
  `else  // PRINTF_COND
    `define PRINTF_COND_ 1
  `endif // PRINTF_COND
`endif // not def PRINTF_COND_"

def source (file : String) : IO (HashMap String Definition) := do
  let s ← IO.FS.readFile file
  let ls := (s.splitOn "\n").toArray
  let mut j := 0
  let mut defs : HashMap String Definition := {}
  let mut plus := false
  while j < ls.size do
    let l := row ls j
    if l == "" || l.startsWith "//" then j := j+1
    else if l == "module plusarg_reader #(" || l == "`ifndef PRINTF_COND_" then
      let isPlus := l.startsWith "module"
      if isPlus then
        require (!plus) "duplicate plusarg_reader"
        plus := true
      for t in (if isPlus then plusarg else prints).splitOn "\n" do
        require (row ls j == t) s!"unexpected preamble or plusarg_reader at line {j+1}"
        j := j+1
    else if l.startsWith "module " then
      let (m,k) ← parse ls j
      require (!defs.contains m.name) s!"duplicate module {m.name}"
      defs := defs.insert m.name m
      j := k
    else throw (IO.userError s!"unrecognized text at {j+1}: {l}")
  require plus "missing plusarg_reader"
  return defs

-- These native source registers disappear from the logical SSA state.
-- Permit precisely this discrepancy. This check does not prove their
-- elimination semantics, nor any correspondence of next-state expressions.
def omitted : Widths := HashMap.ofList [
  ("ptw.gpa_pgoff", 12), ("core.csr.reg_mstatus_vs", 2),
  ("ptw.aux_pte_reserved_for_future", 10), ("ptw.aux_count", 2)]

-- Wires 0..28 are primary inputs, followed by state, in SSA order.
-- The port proof selects these source names at fixed ABI positions.
def portIndices (native : Bool) : Array (Nat × String × Nat) := Id.run do
  let mut fixed := #[(28,"reset",1), (if native then 42938 else 23881,"fcStart",1),
    (if native then 7119 else 5667,"core.csr.large_1",58),
    (if native then 7241 else 5780,"core.csr.small_1",6),
    (if native then 18458 else 12255,"core.rob.rob_head",5),
    (if native then 18559 else 12356,"core.rob.rob_tail",5)]
  let mut k := 29
  for (q, width) in [("In_b",380), ("In_d",294), ("Out_a",382), ("Out_c",350), ("Out_e",8)] do
    for (field,bits) in [("deq_ptr_value",1), ("enq_ptr_value",1), ("maybe_full",1), ("ram_ext.Memory",width)] do
      fixed := fixed.push (k,"buffer.node" ++ q ++ "_q." ++ field,bits)
      k := k+1
  -- The write side also reads five handshake inputs, the upstream
  -- buffer slots, and the four arbitration registers.
  for (i,pin) in [(0,"a_ready"),(9,"b_valid"),(10,"c_ready"),(19,"d_valid"),(20,"e_ready")] do
    fixed := fixed.push (i,"auto_buffer_out_" ++ pin,1)
  -- The inbound packets reference each of these payload bits.
  for (i,key,w) in [(1,"b_bits_address",32),(2,"b_bits_corrupt",1),(3,"b_bits_data",128),
      (4,"b_bits_mask",16),(5,"b_bits_opcode",3),(6,"b_bits_param",2),(7,"b_bits_size",4),
      (8,"b_bits_source",4),(11,"d_bits_corrupt",1),(12,"d_bits_data",128),
      (13,"d_bits_denied",1),(14,"d_bits_opcode",3),(15,"d_bits_param",2),
      (16,"d_bits_sink",4),(17,"d_bits_size",4),(18,"d_bits_source",4)] do
    fixed := fixed.push (i,"auto_buffer_out_" ++ key,w)
  for (a,b,key,w) in [(6638,5594,"b2_mispredict",1),(6743,5605,"b2_uop_rob_idx",7),
      (7117,5665,"csr.io_status_cease_r",1),(7145,5689,"csr.reg_mcountinhibit",5),
      (7239,5778,"csr.reg_wfi",1),(17927,11835,"rob.r_partial_row",1),(18558,12355,"rob.rob_state",2),
      (29714,13741,"unique_exe_unit_0.c_bits_addr_REG",64),
      (29715,13742,"unique_exe_unit_0.c_bits_data_REG",64),
      (29721,13744,"unique_exe_unit_0.c_bits_uop_REG_csr_cmd",3),
      (29827,13748,"unique_exe_unit_0.c_valid_REG",1)] do
    fixed := fixed.push (if native then a else b,"core." ++ key,w)
  -- FIRRTL prunes unused payload bits in three incoming buffers.
  for (n,q,width) in [(1,"In_b",if native then 378 else 82),
                      (1,"In_d",if native then 292 else 288), (1,"Out_a",380), (1,"Out_c",348),
                      (1,"Out_e",8), (2,"In_d",if native then 288 else 270), (2,"Out_a",376)] do
    for (field,bits) in [("deq_ptr_value",1), ("enq_ptr_value",1), ("maybe_full",1), ("ram_ext.Memory",width)] do
      fixed := fixed.push (k,"buffer_" ++ toString n ++ ".node" ++ q ++ "_q." ++ field,bits)
      k := k+1
  k := if native then 55541 else 35068
  for (field,bits) in [("beatsLeft",8),("readys_mask",2),("state_0",1),("state_1",1)] do
    fixed := fixed.push (k,"tlMasterXbar." ++ field,bits)
    k := k+1
  let names := (["", "1_", "2_"].flatMap (fun bank =>
    (List.range 32).map (fun i => "core.rob.rob_val_" ++ bank ++ toString i))).mergeSort
  for r in names, i in [:96] do
    fixed := fixed.push ((if native then 28929 else 13510) + i,r,1)
  return fixed

-- Compare the exact literal inventory compiled into the pipeline proof
-- with the source hierarchy and the ABI, including the memory preceding
-- each set of address, enable and direction registers.
def pipelineSlots (entries : Array (String × Nat)) (native : Bool) : IO Nat := do
  let source := include_str "BoomPipeLink.lean"
  let key := if native then "hw" else "firrtl"
  let [_,rest] := source.splitOn ("def " ++ key ++ " : List Entry := [\n")
    | throw (IO.userError "missing read pipeline inventory")
  let mut count := 0
  let mut banks := 0
  for line in ((rest.splitOn "⟩]").head!.splitOn "⟩,\n") do
    let [_,index,bits,rw,quoted] := line.splitOn ", "
      | throw (IO.userError s!"invalid read port entry {line}")
    let j ← number index
    let w ← number bits
    let path := pop (drop quoted 1)
    require (entries[j]?.map Prod.fst == some (path ++ ".Memory")) s!"bad memory slot {j}"
    let names := if rw == "true" then [("_RW0_raddr_d0",w),("_RW0_ren_d0",1),("_RW0_rmode_d0",1)]
      else [("_R0_addr_d0",w),("_R0_en_d0",1)]
    for (name,width) in names, i in [:names.length] do
      require (entries[j+i+1]? == some (path ++ "." ++ name,width))
        s!"bad registered read port {path}.{name}"
      count := count+1
    banks := banks+1
  require (banks == 67 && count == 155) "incomplete read port inventory"
  return count

def signature (file : String) (paths : Widths) (top : Definition) (native : Bool) : IO Json := do
  let h ← IO.FS.Handle.mk file .read
  let header ← IO.ofExcept (Json.parse (← h.getLine))
  let clock : String ← IO.ofExcept (header.getObjValAs? _ "clock")
  require (clock == "clock") s!"unexpected SSA clock {clock}"
  for (direction, expected) in [("inputs",top.inputs.erase clock), ("outputs",top.outputs)] do
    let ports : Array (String × Nat) ← IO.ofExcept (header.getObjValAs? _ direction)
    let mut names : Names := {}
    for (key, w) in ports do
      require (expected.contains key && !names.contains key && top.pins[key]? == some w)
        s!"{direction}: unexpected SSA pin {key}"
      names := names.insert key
    require (names.size == expected.size) s!"missing SSA {direction}"
  let entries : Array (String × Nat) ← IO.ofExcept (header.getObjValAs? _ "state")
  let inputs : Array (String × Nat) ← IO.ofExcept (header.getObjValAs? _ "inputs")
  let fixed := portIndices native
  require (inputs.size == 29 && fixed.size == 186) "unexpected tile ABI"
  let pipelines ← pipelineSlots entries native
  for (i,key,bits) in fixed do
    let actual := if i < inputs.size then inputs[i]? else entries[i-inputs.size]?
    require (actual == some (key,bits)) s!"SSA wire {i}: expected {key}, got {actual}"
  let mut seen : Names := {}
  for (name, w) in entries do
    require (paths[name]? == some w && !seen.contains name) s!"SSA state {name}: expected {paths[name]?}, got {w}"
    seen := seen.insert name
  let mut extra := #[]
  for (key,w) in paths do
    if !seen.contains key then
      require (native && omitted[key]? == some w) s!"unexpected source-only state {key} ({w} bits)"
      extra := extra.push key
  require (extra.size == (if native then omitted.size else 0)) "changed source-only state set"
  return Json.mkObj [("matched", toJson seen.size), ("sourceOnly", toJson extra.size),
    ("omissions", toJson extra), ("portIndicesChecked", toJson fixed.size),
    ("pipelineRegistersChecked", toJson pipelines)]

def check (file : String) (ssa : Option String) (native : Bool) : IO Json := do
  let defs ← source file
  let some top := defs["BoomTile"]? | throw (IO.userError "missing tile")
  for (n, d) in defs do
    let mut driven := d.targets
    for c in d.children do
      let some target := defs[c.kind]? | throw (IO.userError s!"missing definition {c.kind}")
      require (c.pins.size == target.pins.size && target.pins.all (fun k _ => c.pins.contains k))
        s!"{n}.{c.name}: wrong pins for {c.kind} ({c.pins.size} of {target.pins.size})"
      require (c.clocks == 0 || d.controls.contains "clock") s!"{n}.{c.name}: missing parent clock"
      for key in target.outputs do
        let raw := c.pins.getD key ""
        if raw != "(/* unused */)" && raw != "()" then
          let dst := drop (pop raw) 1
          require (raw.startsWith "(" && raw.endsWith ")" &&
            (d.wires.contains dst || d.outputs.contains dst) && !driven.contains dst)
            s!"{n}.{c.name}: illegal or duplicate output driver .{key} {raw}"
          driven := driven.insert dst
  let mut paths : Widths := {}
  let mut jobs := [("BoomTile","")]
  let mut seen : Names := {}
  let mut st : Stats := {}
  let mut bits := 0
  let mut bitmapBits := 0
  while !jobs.isEmpty do
    let (kind, root) := jobs.head!
    jobs := jobs.tail!
    let some d := defs[kind]? | throw (IO.userError s!"missing {kind}")
    seen := seen.insert kind
    st := {st with
      instances := st.instances+1
      banks := st.banks+d.stats.banks
      lanes := st.lanes+d.stats.lanes
      starts := st.starts+d.stats.starts
      assertions := st.assertions+d.stats.assertions
      normalWrites := st.normalWrites+d.stats.normalWrites
      maskedOutputs := st.maskedOutputs+d.stats.maskedOutputs
      plusargs := st.plusargs+d.stats.plusargs
      cleared := st.cleared+d.stats.cleared }
    for (key,w) in d.state do
      if key.startsWith "fcValid_" then
        bitmapBits := bitmapBits + w
      else
        let path := root ++ key
        require (!paths.contains path) s!"duplicate {path}"
        paths := paths.insert path w
        bits := bits+w
    for c in d.children do
      require (root.length < 2048 && st.instances < 100000) "cycle or hierarchy limit"
      jobs := (c.kind, root ++ c.name ++ ".") :: jobs
      st := {st with ports := st.ports+c.pins.size, clocks := st.clocks+c.clocks}
  require (st.starts == 1 && st.plusargs == 1 && st.banks > 0 && seen.size == defs.size)
    "unexpected BOOM hierarchy"
  let sig ← match ssa with | some path => signature path paths top native | none => pure Json.null
  return Json.mkObj [("modules", toJson defs.size), ("reachable", toJson seen.size),
    ("hierarchy", toJson st), ("statePaths", toJson paths.size), ("stateBits",toJson bits),
    ("bitmapBits",toJson bitmapBits), ("signature",sig), ("signatureChecked", toJson ssa.isSome)]

end BoomSource

def main (args : List String) : IO Unit := do
  unless args.length == 2 || args.length == 4 do
    throw (IO.userError "expected hw.sv firrtl.sv [hw.ssa firrtl.ssa]")
  let hw ← BoomSource.check args[0]! args[2]? true
  let ref ← BoomSource.check args[1]! args[3]? false
  IO.println (Json.mkObj [("hw",hw), ("firrtl",ref)]).compress
