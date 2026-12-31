import Init.Data.String
import Std.Tactic.BVDecide

/- The only changed BOOM leaves are edge-written memories. Model each
   independently writable lane as a word. The caller supplies the values of
   the unchanged SV expressions at the sampling point, including pipelined
   addresses and output enables. No protocol or exclusivity is assumed. -/
namespace BoomSRAM

structure Write where
  guardExpr : String
  addr : String
  lane : Nat
  data : String

structure Read where
  pin : String
  enable : String
  addr : String

structure Bank where
  header : String
  depth : Nat
  bits : Nat
  lanes : Nat
  pipeline : String
  clock : String
  writes : List Write
  reads : List Read

structure Signals where
  guardVal : String → Bool
  address : String → Nat
  value : String → Nat

-- Row, lane and bit coordinates. Only addressed rows and lane bits are
-- observed. Padding the function outside the array requires no assumptions.
abbrev Word := Nat → Bool
abbrev Words := Nat → Nat → Word
abbrev Valid := Nat → Nat → Bool
structure Physical where
  data : Words
  valid : Valid

def image (p : Physical) : Words :=
  fun r l b => p.data r l b && p.valid r l

def hit (m : Bank) (i : Signals) (w : Write) (r l : Nat) : Bool :=
  i.guardVal w.guardExpr && decide (r < m.depth) && (i.address w.addr == r) && (w.lane == l)

-- An ordered list of nonblocking assignments. A later enabled assignment
-- to the same cell wins. Reads always see the pre-edge array.
def store (m : Bank) (i : Signals) (q : Words) (w : Write) : Words :=
  fun r l => if hit m i w r l then Nat.testBit (i.value w.data) else q r l

def mark (m : Bank) (i : Signals) (v : Valid) (w : Write) : Valid :=
  fun r l => if hit m i w r l then true else v r l

def clearStep (m : Bank) (i : Signals) (q : Words) : Words :=
  if i.guardVal "fcClear" then fun _ _ _ => false else m.writes.foldl (store m i) q

def sramStep (m : Bank) (i : Signals) (p : Physical) : Physical :=
  ⟨m.writes.foldl (store m i) p.data,
   if i.guardVal "fcClear" then fun _ _ => false else m.writes.foldl (mark m i) p.valid⟩

theorem forwarding (m : Bank) (i : Signals) (p : Physical) (w : Write) :
    image ⟨store m i p.data w, mark m i p.valid w⟩ = store m i (image p) w := by
  funext r l b
  simp only [image, store, mark]
  split <;> first | rfl | simp

theorem allWrites (m : Bank) (i : Signals) (p : Physical) (ws : List Write) :
    image ⟨ws.foldl (store m i) p.data, ws.foldl (mark m i) p.valid⟩ =
      ws.foldl (store m i) (image p) := by
  induction ws generalizing p with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons, ← forwarding]
    exact ih ⟨_, _⟩

theorem successor (m : Bank) (i : Signals) (p : Physical) :
    image (sramStep m i p) = clearStep m i (image p) := by
  cases h : i.guardVal "fcClear" with
  | false => simpa [sramStep, clearStep, h] using allWrites m i p m.writes
  | true =>
    funext r l b
    simp [sramStep, clearStep, h, image]

-- Disabled reads use the two-state synthesis interpretation of 'x.
def clearRead (m : Bank) (q : Words) (i : Signals) (a : Read) (n : Nat) : Bool :=
  let r := i.address a.addr
  if i.guardVal a.enable && decide (r < m.depth) then q r (n / m.bits) (n % m.bits)
  else false

def sramRead (m : Bank) (p : Physical) (i : Signals) (a : Read) (n : Nat) : Bool :=
  let r := i.address a.addr
  let lane := n / m.bits
  if i.guardVal a.enable && decide (r < m.depth) then
    p.data r lane (n % m.bits) && p.valid r lane
  else false

theorem outputs (m : Bank) (p : Physical) : sramRead m p = clearRead m (image p) := rfl

/- A simultaneous replacement theorem. The index is an *instance*, so two
   uses of the same module need not agree on payload, valid bits or drives.
   A controller can consult any read ports before deciding any signal.
   This permits feedback from response data to addresses and writes. -/
abbrev Reader := Signals → Read → Nat → Bool
variable {ι Q I O : Type}
abbrev Controller (ι Q I O : Type) := Q → I → (ι → Reader) → O × Q × (ι → Signals)

def logical (m : ι → Bank) (ctrl : Controller ι Q I O) (q : Q) (s : ι → Words) :
    List I → List O × Q × (ι → Words)
  | [] => ([], q, s)
  | i :: is =>
    let now := ctrl q i (fun j => clearRead (m j) (s j))
    let later := logical m ctrl now.2.1 (fun j => clearStep (m j) (now.2.2 j) (s j)) is
    (now.1 :: later.1, later.2)

def physical (m : ι → Bank) (ctrl : Controller ι Q I O) (q : Q) (s : ι → Physical) :
    List I → List O × Q × (ι → Physical)
  | [] => ([], q, s)
  | i :: is =>
    let now := ctrl q i (fun j => sramRead (m j) (s j))
    let later := physical m ctrl now.2.1 (fun j => sramStep (m j) (now.2.2 j) (s j)) is
    (now.1 :: later.1, later.2)

def project (trace : List O × Q × (ι → Physical)) : List O × Q × (ι → Words) :=
  (trace.1, trace.2.1, fun j => image (trace.2.2 j))

theorem feedback (m : ι → Bank) (ctrl : Controller ι Q I O) (q : Q)
    (s : ι → Physical) (xs : List I) :
    project (physical m ctrl q s xs) = logical m ctrl q (fun j => image (s j)) xs := by
  induction xs generalizing q s with
  | nil => rfl
  | cons i is ih =>
    let now := ctrl q i (fun j => sramRead (m j) (s j))
    have next := ih now.2.1 (fun j => sramStep (m j) (now.2.2 j) (s j))
    simp only [successor] at next
    exact congrArg (fun t => (now.1 :: t.1, t.2)) next

-- Exact serialization of the common restricted RAM IR. Expressions
-- (enable/address/data) are shared opaque input cones. Only the memory
-- declaration, destination slices, writes and reads are reconstructed.
def lines {α : Type} (xs : List α) (f : α → String) := String.join (xs.map f)
def valid (l : Nat) := "fcValid_" ++ toString l
def declaration (m : Bank) : String :=
  let width := m.bits * m.lanes
  let range := if width == 1 then "" else "[" ++ toString (width-1) ++ ":0] "
  "  var logic " ++ range ++ "Memory[0:" ++ toString (m.depth-1) ++ "];\n"

def payload (m : Bank) (w : Write) : String :=
  let low := String.ofList (Nat.toDigits 16 (w.lane * m.bits)) |>.toUpper
  let sel := if m.lanes == 1 then "" else "[32'h" ++ low ++ " +: " ++ toString m.bits ++ "]"
  "    if (" ++ w.guardExpr ++ ")\n      Memory[" ++ w.addr ++ "]" ++ sel ++ " <= " ++ w.data ++ ";\n"

def output (isSRAM : Bool) (m : Bank) (a : Read) : String :=
  let row := "Memory[" ++ a.addr ++ "]"
  let mask := String.intercalate ", " ((List.range m.lanes).reverse.map fun l =>
    "{" ++ toString m.bits ++ "{" ++ valid l ++ "[" ++ a.addr ++ "]}}")
  let value := if isSRAM then "(" ++ row ++ " & {" ++ mask ++ "})" else row
  "  assign " ++ a.pin ++ " = " ++ a.enable ++ " ? " ++ value ++ " : " ++
    toString (m.lanes * m.bits) ++ "'bx;\n"

def render (m : Bank) (isSRAM : Bool) : String :=
  let edge := "  always @(posedge " ++ m.clock ++ ") begin\n"
  let stop := "  end // always @(posedge)\n"
  let rows := List.range m.lanes
  let writes := lines m.writes (payload m)
  let logic := if isSRAM then
      (lines rows fun l => "  var logic [" ++ toString (m.depth-1) ++ ":0] " ++ valid l ++ ";\n") ++
      edge ++ writes ++ stop ++ edge ++ "    if (fcClear) begin\n" ++
      (lines rows fun l => "      " ++ valid l ++ " <= '0;\n") ++ "    end else begin\n" ++
      (lines m.writes fun w => "      if (" ++ w.guardExpr ++ ")\n        " ++ valid w.lane ++
         "[" ++ w.addr ++ "] <= 1'b1;\n") ++ "    end\n" ++ stop
    else
      edge ++ "    if (fcClear) begin\n      Memory <= '{default:'0};\n    end else begin\n" ++
      writes ++ stop ++ "  end // fcClear\n"
  m.header ++ declaration m ++ m.pipeline ++ logic ++ lines m.reads (output isSRAM m) ++ "endmodule\n\n"

structure Pair where
  bank : Bank
  sramSV : String
  logicalSV : String

def Pair.check (pair : Pair) : Bool :=
  let m := pair.bank
  m.bits > 0 && m.lanes > 0 && m.depth > 0 &&
  m.writes.all (fun w => w.lane < m.lanes) &&
  !m.header.contains "Memory" && !m.pipeline.contains "Memory" &&
  render m true == pair.sramSV && render m false == pair.logicalSV

def Pair.Matches (pair : Pair) : Prop :=
  render pair.bank true = pair.sramSV ∧ render pair.bank false = pair.logicalSV

theorem matches_of_check (p : Pair) (h : p.check = true) : p.Matches := by
  simp only [Pair.check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2, h.2⟩

-- Select arbitrary instances (including replicas) from the checked
-- definition table. The congruence covers both read paths and feedback.
def Certified (table : List Pair) : Prop :=
  (∀ p ∈ table, p.Matches) ∧
  ∀ (ι Q I O : Type) (pick : ι → {p // p ∈ table}) (ctrl : Controller ι Q I O)
    (q : Q) (s : ι → Physical) (xs : List I),
    project (physical (fun j => (pick j).val.bank) ctrl q s xs) =
    logical (fun j => (pick j).val.bank) ctrl q (fun j => image (s j)) xs

theorem certificate {table : List Pair} (h : table.all Pair.check = true) : Certified table :=
  ⟨fun p hp => matches_of_check p (List.all_eq_true.mp h p hp),
   fun _ _ _ _ _ ctrl q s xs => feedback _ ctrl q s xs⟩

end BoomSRAM
