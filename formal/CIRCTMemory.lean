import CIRCTPorts
import BoomSRAMController

/- The SSA program counts rows from the low end of the packed integer.
   A BOOM Memory declared [0:depth-1] counts from the opposite end.
   Link the two conventions before applying the physical validity law. -/
namespace CIRCTSSA.Memory
open BoomSRAM
set_option maxHeartbeats 3000000

def inject (width bits old addr data : Nat) : Nat :=
  if addr * bits < width then
    old ^^^ ((slice old (addr * bits) bits ^^^ data) * 2 ^ (addr * bits))
  else old

theorem inject_eq (ws v : Array Nat) (w a b c : Nat) :
    denote ws v ⟨.arrayInject, w, a, b, c⟩ =
      inject w ws[c]! v[a]! v[b]! v[c]! := rfl

theorem slice_bit (x pos bits i : Nat) :
    (slice x pos bits).testBit i = (decide (i < bits) && x.testBit (pos + i)) := by
  simp only [slice, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

-- One entire row is overwritten. Out-of-range writes and bits outside
-- the selected row retain their old values, even for a partial final row.
theorem inject_bit (width bits old addr data i : Nat) (fits : data < 2 ^ bits) :
    (inject width bits old addr data).testBit i =
      if addr * bits < width ∧ addr * bits ≤ i ∧ i - addr * bits < bits
      then data.testBit (i - addr * bits) else old.testBit i := by
  unfold inject
  by_cases bound : addr * bits < width
  · rw [if_pos bound, Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.testBit_xor, slice_bit]
    by_cases lo : addr * bits ≤ i
    · by_cases hi : i - addr * bits < bits
      · simp [bound, lo, hi, Nat.add_sub_of_le lo]
      · have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)))
        simp [bound, lo, hi, zero]
    · simp [bound, lo]
  · simp [bound]

private theorem slot (n k i : Nat) (hk : 0 < k) :
    (n * k ≤ i ∧ i - n * k < k) ↔ i / k = n := by
  have lo : n ≤ i / k ↔ n * k ≤ i := Nat.le_div_iff_mul_le hk
  have hi : i / k < n + 1 ↔ i < n * k + k := by rw [Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
  omega

private theorem offset (n k i : Nat) (eq : i / k = n) :
    i - n * k = i % k := by
  rw [← eq, Nat.mul_comm]
  have := Nat.mod_add_div i k
  omega

theorem inject_row (rows bits old addr data i : Nat) (pos : 0 < bits) (fits : data < 2 ^ bits) :
    (inject (rows * bits) bits old addr data).testBit i =
      if addr < rows ∧ i / bits = addr then data.testBit (i % bits) else old.testBit i := by
  simp only [inject_bit _ _ _ _ _ _ fits, slot addr bits i pos, Nat.mul_lt_mul_right pos]
  split
  · rename_i h
    rw [offset _ _ _ h.2]
  · rfl

-- The address input has the actual SSA operand width. For non-power-of-two
-- depths, a wrapped reverse index for an absent row is always out of range.
theorem reverse (ws v : Array Nat) (width a b rows : Nat) (nonzero : 0 < rows)
    (depth : rows ≤ 2 ^ width) (last : v[a]! = rows - 1) (bounded : v[b]! < 2 ^ width) :
    let index := denote ws v ⟨.sub, width, a, b, 0⟩
    (index < rows ↔ v[b]! < rows) ∧ (v[b]! < rows → index = rows - 1 - v[b]!) := by
  simp only [denote, last]
  split <;> omega

-- Two extracts preserve the high and low siblings of a masked write.
-- At the ends of the row one or both siblings can have width zero.
def patch (bits off old data : Nat) :=
  (((old >>> (off + bits)) * 2 ^ bits ||| slice data 0 bits) * 2 ^ off) |||
    slice old 0 off

theorem patch_bit (bits off old data i : Nat) :
    (patch bits off old data).testBit i =
    if off ≤ i ∧ i - off < bits then data.testBit (i - off) else old.testBit i := by
  simp only [patch, Nat.testBit_or, Nat.testBit_mul_two_pow, slice_bit, Nat.testBit_shiftRight,
    Nat.zero_add]
  by_cases h : off ≤ i
  · by_cases k : i - off < bits
    · simp [h, k, Nat.not_le.mpr k, Nat.not_lt.mpr h]
    · have ident : off + bits + (i - off - bits) = i := by omega
      simp [h, k, Nat.le_of_not_lt k, Nat.not_lt.mpr h, ident]
  · simp [h, Nat.lt_of_not_le h]

theorem patch_lane (bits lane old data i : Nat) (pos : 0 < bits) :
    (patch bits (lane * bits) old data).testBit i =
    if i / bits = lane then data.testBit (i % bits) else old.testBit i := by
  simp only [patch_bit, slot lane bits i pos]
  split
  · rename_i eq
    rw [offset _ _ _ eq]
  · rfl

private theorem fits_of_high_zero (x w : Nat) (h : ∀ i, w ≤ i → x.testBit i = false) :
    x < 2 ^ w := by
  have eq : x % 2 ^ w = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < w
    · simp [hi]
    · simp [hi, h i (Nat.le_of_not_lt hi)]
  exact eq ▸ Nat.mod_lt x (Nat.two_pow_pos w)

theorem patch_fits (bits lanes lane old data : Nat) (pos : 0 < bits)
    (bound : lane < lanes) (fits : old < 2 ^ (lanes * bits)) :
    patch bits (lane * bits) old data < 2 ^ (lanes * bits) := by
  apply fits_of_high_zero
  intro i hi
  have large := (Nat.le_div_iff_mul_le pos).mpr hi
  rw [patch_lane _ _ _ _ _ pos, if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits
    (Nat.pow_le_pow_right (by decide) hi))

-- This is the two-concat, three-extract normal form of a masked row.
-- The data is already the lane payload selected by the command decoder.
theorem patch_extract (w bits off old data : Nat) (fits : old < 2 ^ w)
    (value : data < 2 ^ bits) (bounds : off + bits ≤ w) :
    patch bits off old data =
      ((slice old (off + bits) (w - (off + bits)) * 2 ^ bits ||| data) * 2 ^ off) |||
        slice old 0 off := by
  have hi : old / 2 ^ (off + bits) < 2 ^ (w - (off + bits)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel bounds]
    exact fits
  simp only [patch, Nat.shiftRight_eq_div_pow, slice, Nat.mod_eq_of_lt hi, Nat.pow_zero,
    Nat.div_one, Nat.mod_eq_of_lt value]

theorem read_row (ws v : Array Nat) (bits a b width : Nat)
    (h : ws[a]! = width) (ok : v[b]! * bits < width) :
    denote ws v ⟨.arrayGet, bits, a, b, 0⟩ = slice v[a]! (v[b]! * bits) bits := by
  simp only [denote, h, ok, if_true]

-- Reconstruct an array_get / lane replacement / array_inject sequence.
-- Rows and lanes outside the array have no effect. Bounds need not be
-- powers of two and multiple writes to one cell are permitted.
def write (s : Shape) (i : Signals) (old : Nat) (w : Write) : Nat :=
  let rowBits := s.lanes * s.bits
  let pos := s.rows - 1 - i.address w.addr
  let prior := slice old (pos * rowBits) rowBits
  let data := patch s.bits (w.lane * s.bits) prior (i.value w.data)
  if i.guardVal w.guardExpr ∧ i.address w.addr < s.rows ∧ w.lane < s.lanes
  then inject s.width rowBits old pos data else old

theorem write_bit (s : Shape) (i : Signals) (old : Nat) (w : Write) (j : Nat)
    (bits : 0 < s.bits) (lanes : 0 < s.lanes) :
    (write s i old w).testBit j =
      if j < s.width ∧ hit s.storage i w (s.rows - 1 - j / s.bits / s.lanes)
          (j / s.bits % s.lanes) then (i.value w.data).testBit (j % s.bits)
      else old.testBit j := by
  let rb := s.lanes * s.bits
  have rb_pos : 0 < rb := Nat.mul_pos lanes bits
  have width : s.width = s.rows * rb := Nat.mul_assoc _ _ _
  have rowIndex : j / s.bits / s.lanes = j / rb := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm s.bits]
  have bound : j / rb < s.rows ↔ j < s.width := by
    rw [width, Nat.div_lt_iff_lt_mul rb_pos]
  have laneBound := Nat.mod_lt (j / s.bits) lanes
  simp only [write, hit, Shape.storage, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq,
    rowIndex]
  split
  · rename_i active
    let pos := s.rows - 1 - i.address w.addr
    have eq : pos < s.rows := by unfold pos; omega
    have fits : slice old (pos * rb) rb < 2 ^ rb := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [width, inject_row _ _ _ _ _ _ rb_pos (patch_fits _ _ _ _ _ bits active.2.2 fits)]
    split
    · rename_i selected
      have hr : j / rb = pos := selected.2
      have small : j < s.width := bound.mp (hr ▸ eq)
      have row : s.rows - 1 - j / rb = i.address w.addr := by
        rw [hr]
        unfold pos
        omega
      rw [patch_lane _ _ _ _ _ bits, Nat.mod_mul_left_div_self,
        Nat.mod_mod_of_dvd j (Nat.dvd_mul_left _ _), slice_bit]
      have recombine : pos * rb + j % rb = j := by
        rw [← hr, Nat.mul_comm, Nat.div_add_mod]
      simp only [show j < s.rows * rb by rwa [← width], row, active.1, active.2.1,
        Nat.mod_lt j rb_pos, decide_true, Bool.true_and, true_and, and_true,
        eq_comm (a := w.lane), recombine]
    · rename_i miss
      have impossible : j < s.width → i.address w.addr ≠ s.rows - 1 - j / rb := by
        intro small alias
        have hj := bound.mpr small
        exact miss ⟨eq, by change j / rb = s.rows - 1 - i.address w.addr; omega⟩
      rw [if_neg (by rw [← width]; intro h; exact impossible h.1 h.2.1.2)]
  · rename_i skip
    rw [if_neg (by
      intro h
      exact skip ⟨h.2.1.1.1, h.2.1.2.symm ▸ h.2.1.1.2, h.2.2.symm ▸ laneBound⟩)]

theorem packed_bit (s : Shape) (q : Words) (j : Nat) (h : j < s.width) :
    (s.pack q).toNat.testBit j =
      q (s.rows - 1 - j / s.bits / s.lanes) (j / s.bits % s.lanes) (j % s.bits) := by
  simp only [BitVec.testBit_toNat, Shape.pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD, List.getElem?_ofFn, dif_pos h, Option.getD_some]

theorem packed_write (s : Shape) (i : Signals) (q : Words) (w : Write)
    (bits : 0 < s.bits) (lanes : 0 < s.lanes) :
    write s i (s.pack q).toNat w = (s.pack (store s.storage i q w)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [write_bit _ _ _ _ _ bits lanes]
  by_cases h : j < s.width
  · simp only [packed_bit _ _ _ h, h, true_and, store]
    split <;> rfl
  · simp only [h, false_and, if_false, BitVec.testBit_toNat,
      BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

-- This fold preserves same-row priority and reads each untouched lane
-- from the most recent intermediate value, even when enabled writes alias.
theorem ordered (s : Shape) (i : Signals) (q : Words) (ws : List Write)
    (bits : 0 < s.bits) (lanes : 0 < s.lanes) :
    ws.foldl (write s i) (s.pack q).toNat =
      (s.pack (ws.foldl (store s.storage i) q)).toNat := by
  induction ws generalizing q with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, List.foldl_cons, packed_write _ _ _ _ bits lanes, ih]

theorem pack_zero (s : Shape) : (s.pack fun _ _ _ => false).toNat = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < s.width
  · simp [packed_bit _ _ _ h]
  · simp [BitVec.testBit_toNat, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

def next (s : Shape) (old : Nat) (clear : Bool) (packet : Nat) :=
  if clear then 0 else s.storage.writes.foldl (write s (s.decode clear packet)) old

theorem logical (s : Shape) (q : Words) (clear : Bool) (packet : Nat)
    (bits : 0 < s.bits) (lanes : 0 < s.lanes) :
    next s (s.pack q).toNat clear packet =
      (s.pack (clearStep s.storage (s.decode clear packet) q)).toNat := by
  cases clear
  · exact ordered s (s.decode false packet) q _ bits lanes
  · exact (pack_zero s).symm

-- The physical RAM may contain arbitrary stale payload at reset.
-- Neither payload nor validity nor the command packet has to start at zero.
theorem advance (s : Shape) (p : Physical) (clear : Bool) (packet : Nat)
    (noise : Words) (bits : 0 < s.bits) (lanes : 0 < s.lanes) :
    next s (s.pack (image p)).toNat clear packet =
      (s.pack (image (s.advance p clear packet noise))).toNat := by
  cases clear
  · rw [Shape.active, logical _ _ _ _ bits lanes]
  · rw [Shape.reset, pack_zero]
    rfl

end CIRCTSSA.Memory
