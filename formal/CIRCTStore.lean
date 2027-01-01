import CIRCTNext
import BoomFullTrace

/- A normalized HW/Comb implementation of each packed write packet.
   These instructions start at the packet interface of the verified banks.
   The separate graph certificates start at the original SSA operands. -/
namespace CIRCTSSA.Memory
open BoomSRAM
set_option maxHeartbeats 3000000

def select (w : Nat) (flag : Bool) (yes no : Nat) :=
  denote #[] #[flag.toNat, yes, no] ⟨.mux, w, 0, 1, 2⟩

theorem select_eq (w : Nat) (flag : Bool) (yes no : Nat) :
    select w flag yes no = if flag then yes else no := by
  cases flag <;> rfl

def index (s : Shape) (addr : Nat) :=
  denote #[] #[s.rows - 1, addr] ⟨.sub, s.addressBits, 0, 1, 0⟩

def priorRow (s : Shape) (old idx : Nat) :=
  denote #[s.width] #[old, idx] ⟨.arrayGet, s.lanes * s.bits, 0, 1, 0⟩

def insertRow (s : Shape) (old idx data : Nat) :=
  denote #[s.width, s.addressBits, s.lanes * s.bits] #[old, idx, data]
    ⟨.arrayInject, s.width, 0, 1, 2⟩

-- A write at either edge does not have an empty sibling in hardware.
-- Construct only nonempty extracts and concatenations.
def cut (value atBit length : Nat) :=
  if length = 0 then 0 else denote #[] #[value] ⟨.extract, length, 0, atBit, 0⟩

def joinParts (hi lo w v : Nat) :=
  if w = 0 then lo else if v = 0 then hi else
    denote #[] #[hi, lo] ⟨.concat, w + v, 0, 1, v⟩

def edit (w bits off old data : Nat) :=
  let h := w - (off + bits)
  let upper := cut old (off + bits) h
  let lower := cut old 0 off
  joinParts (joinParts upper data h bits) lower (h + bits) off

theorem cut_eq (value atBit length : Nat) :
    cut value atBit length = slice value atBit length := by
  unfold cut
  split
  · next h => simp [h, slice, Nat.mod_one]
  rfl

theorem joinParts_eq (hi lo w v : Nat) (a : w = 0 → hi = 0) (b : v = 0 → lo = 0) :
    joinParts hi lo w v = (hi * 2 ^ v ||| lo) := by
  unfold joinParts
  split
  · next h => simp [a h]
  split
  · next h => simp [b h, h]
  rfl

theorem edit_eq (w bits off old data : Nat) (pos : 0 < bits)
    (fits : old < 2 ^ w) (value : data < 2 ^ bits) (bounds : off + bits ≤ w) :
    edit w bits off old data = patch bits off old data := by
  simp only [edit, cut_eq, patch_extract _ _ _ _ _ fits value bounds]
  rw [joinParts_eq _ _ _ _ (by omega) (by intro h; simp [slice, h, Nat.mod_one]),
    joinParts_eq _ _ _ _ (by intro h; simp [slice, h, Nat.mod_one]) (by omega)]

def ssaWrite (s : Shape) (i : Signals) (old : Nat) (w : Write) :=
  let addr := index s (i.address w.addr)
  let prior := priorRow s old addr
  let merged := edit (s.lanes * s.bits) s.bits (w.lane * s.bits) prior (i.value w.data)
  select s.width (i.guardVal w.guardExpr) (insertRow s old addr merged) old

-- The address and data bounds will follow from the decoder. The original
-- width of the subtraction matters for absent rows in a non-power-of-two memory.
theorem ssaWrite_eq (s : Shape) (i : Signals) (old : Nat) (w : Write)
    (bits : 0 < s.bits) (nonzero : 0 < s.rows) (depth : s.rows ≤ 2 ^ s.addressBits)
    (addr : i.address w.addr < 2 ^ s.addressBits) (lane : w.lane < s.lanes)
    (data : i.value w.data < 2 ^ s.bits) :
    ssaWrite s i old w = write s i old w := by
  have rev : (index s (i.address w.addr) < s.rows ↔ i.address w.addr < s.rows) ∧
      (i.address w.addr < s.rows → index s (i.address w.addr) = s.rows - 1 - i.address w.addr) :=
    reverse #[] #[s.rows - 1, i.address w.addr] s.addressBits 0 1 s.rows nonzero depth rfl addr
  have rb := Nat.mul_pos (Nat.zero_lt_of_lt lane) bits
  have below (x : Nat) : x * (s.lanes * s.bits) < s.width ↔ x < s.rows := by
    simp only [Shape.width, Nat.mul_assoc, Nat.mul_lt_mul_right rb]
  have ins (x y : Nat) : insertRow s old x y = inject s.width (s.lanes * s.bits) old x y := rfl
  simp only [ssaWrite, select_eq, write, ins]
  by_cases h : i.address w.addr < s.rows
  · let x := s.rows - 1 - i.address w.addr
    have atRow : x * (s.lanes * s.bits) < s.width := (below x).mpr (by unfold x; omega)
    have read : priorRow s old x = slice old (x * (s.lanes * s.bits)) (s.lanes * s.bits) :=
      read_row #[s.width] #[old, x] (s.lanes * s.bits) 0 1 s.width rfl atRow
    have endBit : w.lane * s.bits + s.bits ≤ s.lanes * s.bits := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ lane
    have fits : priorRow s old x < 2 ^ (s.lanes * s.bits) := by
      rw [read]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [rev.2 h, h, lane, and_true]
    rw [edit_eq _ _ _ _ _ bits fits data endBit, read]
  · simp only [inject, below, rev.1, h, false_and, and_false, if_false, ite_self]

def ssaNext (s : Shape) (old : Nat) (clear : Bool) (packet : Nat) :=
  select s.width clear 0 (s.storage.writes.foldl (ssaWrite s (s.decode clear packet)) old)

def valid (s : Shape) : Bool :=
  0 < s.rows && s.rows ≤ 2 ^ s.addressBits && 0 < s.lanes && 0 < s.bits &&
  s.storage.writes.all (fun w => w.lane < s.lanes)

theorem ssaNext_eq (s : Shape) (old : Nat) (clear : Bool) (packet : Nat) (ok : valid s = true) :
    ssaNext s old clear packet = next s old clear packet := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at ok
  generalize wlist : s.storage.writes = ws at *
  unfold ssaNext next
  rw [select_eq, wlist]
  have eq (q : Nat) (l : List Write) (lanes : ∀ w ∈ l, w.lane < s.lanes) :
      l.foldl (ssaWrite s (s.decode clear packet)) q = l.foldl (write s (s.decode clear packet)) q := by
    induction l generalizing q with
    | nil => rfl
    | cons w rest ih =>
      rw [List.foldl_cons, List.foldl_cons, ssaWrite_eq s _ q w ok.1.2 ok.1.1.1.1
        ok.1.1.1.2 (Nat.mod_lt _ (Nat.two_pow_pos _)) (lanes w (by simp))
        (Nat.mod_lt _ (Nat.two_pow_pos _))]
      exact ih _ (fun x hx => lanes x (List.mem_cons_of_mem _ hx))
  rw [eq old ws ok.2]

theorem ssaAdvance (s : Shape) (p : Physical) (clear : Bool) (packet : Nat)
    (noise : Words) (ok : valid s = true) :
    ssaNext s (s.pack (image p)).toNat clear packet =
      (s.pack (image (s.advance p clear packet noise))).toNat := by
  rw [ssaNext_eq _ _ _ _ ok]
  simp only [valid, Bool.and_eq_true, decide_eq_true_iff] at ok
  exact advance s p clear packet noise ok.1.2 ok.1.1.2

open BoomFullTrace

-- Validate every concrete slot by kernel reduction, independently of the
-- command generator and the library's separate memory-port checks.
def geometry :=
  (List.ofFn fun j : Index => valid (slots.get j).1).all id

theorem checked : geometry = true := by decide +kernel

theorem slot_valid (j : Index) : valid (slots.get j).1 = true := by
  exact (List.all_eq_true.mp checked) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)

-- Execute the CIRCT packet program at the actual command selector in each
-- of the 96 slots. The reset payload is arbitrary at every step.
theorem storeAll (p : Storage) (clear : Bool) (frame : State) (noise : Payload) (j : Index) :
    let spec := slots.get j
    ssaNext spec.1 (spec.1.pack (image (p j))).toNat clear (spec.2 frame) =
      (spec.1.pack (image (BoomFullTrace.storeAll p clear frame noise j))).toNat :=
  ssaAdvance _ _ _ _ _ (slot_valid j)

theorem physical (f : Circuit) (q : RawState) (i : Stimulus) (noise : Payload) (j : Index) :
    let spec := slots.get j
    ssaNext spec.1 (spec.1.pack (image (q.2 j))).toNat (decide (resetPin i.1 = 1))
        (spec.2 (fire f q i).2) =
      (spec.1.pack (image ((physicalStep f q i noise).2.2 j))).toNat :=
  storeAll _ _ _ _ j

-- Compile decoded lane writes to the same row-transaction language as the
-- graph extractor. Constructing the next row uses the prior write's result,
-- never a read from a future edge or from a queued packet.
def rowWrite (s : Shape) (i : Signals) (old : Nat) (w : Write) : Private.Next.Write :=
  let addr := index s (i.address w.addr)
  let prior := priorRow s old addr
  let merged := edit (s.lanes * s.bits) s.bits (w.lane * s.bits) prior (i.value w.data)
  ⟨s.width, s.lanes * s.bits, addr, merged⟩

def emit (s : Shape) (i : Signals) : Nat → List Write → List Private.Next.Write
  | _, [] => []
  | old, w :: ws =>
    if i.guardVal w.guardExpr then
      let r := rowWrite s i old w
      r :: emit s i (Private.Next.Write.apply old r) ws
    else emit s i old ws

theorem emitted (s : Shape) (i : Signals) (old : Nat) (ws : List Write) :
    (emit s i old ws).foldl Private.Next.Write.apply old =
      ws.foldl (ssaWrite s i) old := by
  induction ws generalizing old with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, emit, ssaWrite, select_eq]
    split
    · rw [List.foldl_cons, ih]; rfl
    · exact ih old

def packet (s : Shape) (old : Nat) (clear : Bool) (cmd : Nat) : Private.Next.Packet :=
  if clear then ⟨true, []⟩
  else ⟨false, emit s (s.decode clear cmd) old s.storage.writes⟩

theorem applyPacket (s : Shape) (old : Nat) (clear : Bool) (cmd : Nat) :
    (packet s old clear cmd).apply old = ssaNext s old clear cmd := by
  unfold ssaNext
  rw [select_eq]
  cases clear
  · exact emitted _ _ _ _
  · rfl

theorem physicalPacket (f : Circuit) (q : RawState) (i : Stimulus) (noise : Payload) (j : Index) :
    let spec := slots.get j
    let old := (spec.1.pack (image (q.2 j))).toNat
    (packet spec.1 old (decide (resetPin i.1 = 1)) (spec.2 (fire f q i).2)).apply old =
      (spec.1.pack (image ((physicalStep f q i noise).2.2 j))).toNat := by
  intro spec old
  rw [applyPacket]
  exact physical f q i noise j

end CIRCTSSA.Memory
