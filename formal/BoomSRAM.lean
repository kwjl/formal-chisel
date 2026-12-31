import Init.Data.ByteArray.Lemmas
import Init.Data.UInt.Lemmas
import Init.Data.String
import Std.Tactic.BVDecide

/- The only changed BOOM leaves are edge-written memories. Model each
   independently writable lane as a word. The caller supplies the values of
   the unchanged SV expressions at the sampling point, including pipelined
   addresses and output enables. No protocol or exclusivity is assumed. -/
namespace BoomSRAM

-- A lossless little-endian byte string. The explicit length preserves
-- all zero bytes. Concatenation and equality reduce on kernel naturals,
-- including complete SV modules that are thousands of bytes long.
structure Bytes where
  size : Nat
  data : Nat
  deriving DecidableEq

namespace Bytes
def pack : List UInt8 → Bytes
  | [] => ⟨0, 0⟩
  | c :: cs =>
    let tail := pack cs
    ⟨tail.size + 1, c.toNat + 256 * tail.data⟩

def str (s : String) : Bytes := pack s.toByteArray.data.toList
instance : Coe String Bytes := ⟨str⟩
instance : Append Bytes where
  append a b := ⟨a.size + b.size, a.data + (b.data <<< (8 * a.size))⟩

theorem pack_append (a b : List UInt8) : pack (a ++ b) = pack a ++ pack b := by
  induction a with
  | nil =>
    change pack b = ⟨0 + (pack b).size, 0 + ((pack b).data <<< 0)⟩
    simp
  | cons c a ih =>
    simp only [List.cons_append, pack, ih]
    simp only [HAppend.hAppend, Append.append, Bytes.mk.injEq]
    constructor
    · omega
    · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_add 8, Nat.mul_one, Nat.pow_add]
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm 256 (_ * _), Nat.mul_assoc]

theorem str_append (s t : String) : str (s ++ t) = str s ++ str t := by
  simp only [str, String.toByteArray_append, ByteArray.toList_data_append, pack_append]

theorem pack_injective {a b : List UInt8} (eq : pack a = pack b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [pack]
  | cons c a ih =>
    cases b with
    | nil => simp [pack] at eq
    | cons d b =>
      simp only [pack, Bytes.mk.injEq, Nat.succ.injEq] at eq
      have lo := congrArg (· % 256) eq.2
      have hi := congrArg (· / 256) eq.2
      have hc : c.toNat < 256 := c.toNat_lt
      have hd : d.toNat < 256 := d.toNat_lt
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at lo
      simp only [Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hc,
                 Nat.div_eq_of_lt hd, Nat.zero_add] at hi
      have cd : c = d := UInt8.toNat_inj.mp lo
      have tail : pack a = pack b := by
        cases ha : pack a
        cases hb : pack b
        simp_all
      rw [cd, ih tail]

theorem str_injective {a b : String} (eq : str a = str b) : a = b :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (pack_injective eq)))

def canonical (b : Bytes) : Bool := b.data < (1 <<< (8 * b.size))

-- Same substring test as the SV parser, evaluated at every byte boundary.
-- Six bytes occupy the low 48 bits of each remaining suffix.
def mentionsMemory (b : Bytes) : Bool :=
  let rec go (value : Nat) : Nat → Bool
    | 0 => false
    | n + 1 => value % (1 <<< 48) == (str "Memory").data || go (value >>> 8) n
  go b.data (b.size - 5)

-- Decimal and upper-case hexadecimal encodings for the printed widths
-- and offsets. In each case the quotient drops until a single digit fits.
def digits (base n : Nat) : Bytes :=
  let rec go (v : Nat) : Nat → Bytes
    | 0 => ⟨0, 0⟩
    | fuel + 1 =>
      let d := v % base
      let digit : Bytes := ⟨1, if d < 10 then 48 + d else 55 + d⟩
      if v < base then digit else go (v / base) fuel ++ digit
  go n (n + 1)
def dec := digits 10

end Bytes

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
  header : Bytes
  depth : Nat
  bits : Nat
  lanes : Nat
  pipeline : Bytes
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
open Bytes (dec)
def join (xs : List Bytes) := xs.foldl (· ++ ·) ⟨0, 0⟩
def lines {α : Type} (xs : List α) (f : α → Bytes) := join (xs.map f)
def valid (l : Nat) := join ["fcValid_", dec l]
def declaration (m : Bank) : Bytes :=
  let width := m.bits * m.lanes
  let range := if width == 1 then ("" : Bytes) else join ["[", dec (width-1), ":0] "]
  join ["  var logic ", range, "Memory[0:", dec (m.depth-1), "];\n"]

def payload (m : Bank) (w : Write) : Bytes :=
  let low := Bytes.digits 16 (w.lane * m.bits)
  let sel := if m.lanes == 1 then ("" : Bytes) else join ["[32'h", low, " +: ", dec m.bits, "]"]
  join ["    if (", w.guardExpr, ")\n      Memory[", w.addr, "]", sel, " <= ", w.data, ";\n"]

def output (isSRAM : Bool) (m : Bank) (a : Read) : Bytes :=
  let row := join ["Memory[", a.addr, "]"]
  let mask := join (((List.range m.lanes).reverse.map fun l =>
    join ["{", dec m.bits, "{", valid l, "[", a.addr, "]}}"]).intersperse ", ")
  let value := if isSRAM then join ["(", row, " & {", mask, "})"] else row
  join ["  assign ", a.pin, " = ", a.enable, " ? ", value, " : ", dec (m.lanes * m.bits), "'bx;\n"]

def render (m : Bank) (isSRAM : Bool) : Bytes :=
  let edge := join ["  always @(posedge ", m.clock, ") begin\n"]
  let stop := "  end // always @(posedge)\n"
  let rows := List.range m.lanes
  let writes := lines m.writes (payload m)
  let logic := if isSRAM then
      join [lines rows (fun l => join ["  var logic [", dec (m.depth-1), ":0] ", valid l, ";\n"]),
        edge, writes, stop, edge, "    if (fcClear) begin\n",
        lines rows (fun l => join ["      ", valid l, " <= '0;\n"]), "    end else begin\n",
        lines m.writes (fun w => join ["      if (", w.guardExpr, ")\n        ", valid w.lane,
          "[", w.addr, "] <= 1'b1;\n"]), "    end\n", stop]
    else
      join [edge, "    if (fcClear) begin\n      Memory <= '{default:'0};\n    end else begin\n",
        writes, stop, "  end // fcClear\n"]
  join [m.header, declaration m, m.pipeline, logic, lines m.reads (output isSRAM m), "endmodule\n\n"]

structure Pair where
  bank : Bank
  sramSV : Bytes
  logicalSV : Bytes

def Pair.check (pair : Pair) : Bool :=
  let m := pair.bank
  m.bits > 0 && m.lanes > 0 && m.depth > 0 &&
  m.writes.all (fun w => w.lane < m.lanes) &&
  m.header.canonical && m.pipeline.canonical &&
  !m.header.mentionsMemory && !m.pipeline.mentionsMemory &&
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
