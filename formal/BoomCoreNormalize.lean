import Std.Tactic.BVDecide

/-! Word-level normalization of the imported core and fetch updates. -/
namespace BoomCoreNormalize

-- FPU inputs: move reset ahead of the write enable.
theorem enable {α : Type} (r e : Bool) (z d q : α) :
    (bif (r || e) then (bif (r || (e ^^ true)) then z else d) else q) =
    (bif r then z else (bif e then d else q)) := by cases r <;> cases e <;> rfl

theorem bitEnable (r e v a : Bool) :
    (bif (r || e) then ((r ^^ true) && e && v) else a) =
    ((r ^^ true) && (bif e then v else a)) := by cases r <;> cases e <;> rfl

-- FTQ writes: compare the flag and mask as either one word or two fields.
theorem cmp8 (x : BitVec 8) (b : Bool) :
    (BitVec.ofBool b ++ x == 0#9) = ((b || x != 0#8) ^^ true) := by
  revert x b
  decide +kernel

theorem lowMux (x y : BitVec (63 + 1)) (b : Bool) :
    (bif b then x else y).extractLsb' 0 63 =
      (bif b then x.extractLsb' 0 63 else y.extractLsb' 0 63) := by cases b <;> rfl

theorem lowAppend (x : BitVec 63) (b : BitVec 1) :
    (x ++ b).extractLsb' 0 63 = x.extractLsb' 0 62 ++ b := by
  ext i hi
  rw [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_append, BitVec.getElem_append]
  split <;> simp_all [BitVec.getLsbD_eq_getElem]

theorem nonzero (a : BitVec 1) (b : BitVec (15 + 1)) :
    (a ++ b != 0#17) = (a.getLsbD 0 || b != 0#16) := by
  have h : a ++ b = 0#17 ↔ a = 0#1 ∧ b = 0#16 := by
    constructor
    · intro w
      constructor
      · rw [← BitVec.extractLsb'_append_eq_left (a := a) (b := b), w]; rfl
      · rw [← BitVec.extractLsb'_append_eq_right (b := b) (a := a), w]; rfl
    · rintro ⟨rfl, rfl⟩; rfl
  have g : a.getLsbD 0 = (a != 0#1) := by clear h; revert a; decide +kernel
  rw [Bool.eq_iff_iff]
  rw [g]
  simp [h]
  grind

theorem priority (a b c : Bool) :
    (((a ^^ true) && (b ^^ true) && c) || (((a ^^ true) && b) || a)) = ((a || b) || c) := by
  cases a <;> cases b <;> simp

theorem absorb (a b : Bool) : ((a ^^ true) && b || a) = (a || b) := by cases a <;> simp

theorem squash (a b c : Bool) : ((a || ((b ^^ true) && c)) || b) = (a || (b || c)) := by
  rw [Bool.or_assoc, absorb]

-- Expand an eight-bit priority mask by shifts or a narrowing OR tree.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem spread (x : BitVec 8) :
   x ||| (BitVec.ofBool false ++ x.extractLsb' 1 7) ||| (0#2 ++ x.extractLsb' 2 6) |||
   (0#3 ++ x.extractLsb' 3 5) ||| (0#4 ++ x.extractLsb' 4 4) ||| (0#5 ++ x.extractLsb' 5 3) |||
   (0#6 ++ x.extractLsb' 6 2) ||| (0#7 ++ BitVec.ofBool (x.getLsbD 7)) =
     (let a := x.extractLsb' 0 7 ||| x.extractLsb' 1 7
      let b := a.extractLsb' 0 6 ||| x.extractLsb' 2 6
      let c := b.extractLsb' 0 5 ||| x.extractLsb' 3 5
      let d := c.extractLsb' 0 4 ||| x.extractLsb' 4 4
      let e := d.extractLsb' 0 3 ||| x.extractLsb' 5 3
      let f := e.extractLsb' 0 2 ||| x.extractLsb' 6 2
      BitVec.ofBool (x.getLsbD 7) ++ BitVec.ofBool (a.getLsbD 6) ++
      BitVec.ofBool (b.getLsbD 5) ++ BitVec.ofBool (c.getLsbD 4) ++
      BitVec.ofBool (d.getLsbD 3) ++ BitVec.ofBool (e.getLsbD 2) ++
      BitVec.ofBool (f.getLsbD 1) ++ BitVec.ofBool (f.getLsbD 0 || x.getLsbD 7)) := by
  revert x
  decide +kernel

-- Write enables and priority expressions in the immediate rename free list.
theorem hold {α : Type} (r e : Bool) (z d q : α) :
    (bif ((r ^^ true) && (e ^^ true)) then q else
      (bif (((r ^^ true) && (e ^^ true)) || ((e && (r ^^ true)) ^^ true)) then z else d)) =
    (bif (r ^^ true) then (bif e then d else q) else z) := by cases r <;> cases e <;> rfl

theorem zeroFirst (x : BitVec 5) (b : Bool) :
   (b || x == 0#5) = (x == 0#5 || b) := Bool.or_comm ..

theorem eraseGuard (a b : Bool) : (a || (!a && b)) = (a || b) := by cases a <;> rfl

-- Integer register writes select one of eight packed operands.
open BitVec

theorem align (a : BitVec 40) (b : BitVec 6) :
   ((((a ^^^ 1099511627775#40) ||| 63#40) ^^^ 1099511627775#40) ||| (0#34 ++ b)) =
    a.extractLsb' 6 34 ++ b := by
  have h : a.extractLsb' 6 34 ++ a.extractLsb' 0 6 = a := extractLsb'_append_extractLsb'
  rw [← h]
  rw [extractLsb'_append_eq_left]
  change ((((a.extractLsb' 6 34 ++ a.extractLsb' 0 6 ^^^ (allOnes 34 ++ allOnes 6)) ||| (0#34 ++ allOnes 6)) ^^^
    (allOnes 34 ++ allOnes 6)) ||| (0#34 ++ b)) = _
  rw [xor_append, or_append, xor_append, or_append]
  simp only [or_append, or_zero, or_allOnes, xor_self, xor_assoc, xor_zero, zero_or]

theorem select8 (s : BitVec 3) (a b d : BitVec 64) (p : BitVec 5) (q : BitVec 3) :
    (let v := 0#64 ++ BitVec.replicate 2 d ++ 0#59 ++ p ++ 0#61 ++ q ++ 0#64 ++ a ++ b
     bif s == 7#3 then v.extractLsb' 448 64 else
     bif s == 6#3 then v.extractLsb' 384 64 else
     bif s == 5#3 then v.extractLsb' 320 64 else
     bif s == 4#3 then v.extractLsb' 256 64 else
     bif s == 3#3 then v.extractLsb' 192 64 else
     bif s == 2#3 then v.extractLsb' 128 64 else
     bif s == 1#3 then v.extractLsb' 64 64 else v.extractLsb' 0 64) =
    (bif s == 6#3 || s == 5#3 then d else
     bif s == 3#3 then 0#61 ++ q else
     bif s == 0#3 then b else
     bif s == 4#3 then 0#59 ++ p else
     bif s == 1#3 then a else 0#64) := by
  have hs : s = 0#3 ∨ s = 1#3 ∨ s = 2#3 ∨ s = 3#3 ∨
      s = 4#3 ∨ s = 5#3 ∨ s = 6#3 ∨ s = 7#3 := by revert s; decide +kernel
  have hr : BitVec.replicate 2 d = d ++ d := by
    change BitVec.replicate (1 + 1) d = d ++ d
    rw [replicate_succ, replicate_one]; rfl
  rw [hr, append_assoc (x₂ := 0#59) (x₃ := p), append_assoc (x₂ := 0#61) (x₃ := q)]
  simp only [BitVec.cast_eq]
  simp (disch := decide) only [
     extractLsb'_append_eq_of_add_le, extractLsb'_append_eq_of_le, Nat.reduceSub, extractLsb'_eq_self]
  simp only [Nat.reduceAdd, Nat.reduceSub, extractLsb'_eq_self]
  rcases hs with h | h | h | h | h | h | h | h <;> subst s <;> rfl

-- IEEE recoding packs a flag into the low exponent bit.
theorem orBit (x : BitVec 3) (b : Bool) :
    x ||| (0#2 ++ ofBool b) = x.extractLsb' 1 2 ++ ofBool (x.getLsbD 0 || b) := by
  revert x b
  decide +kernel

theorem top3 (x : BitVec 3) (b : Bool) :
    (x ||| (0#2 ++ ofBool b)).getLsbD 2 = x.getLsbD 2 := by
  revert x b
  decide +kernel

theorem low2 (x : BitVec 3) (b : Bool) :
    (x ||| (0#2 ++ ofBool b)).extractLsb' 0 2 =
      ofBool (x.getLsbD 1) ++ ofBool (x.getLsbD 0 || b) := by
  revert x b
  decide +kernel

theorem fpPrefix {w : Nat} (p : BitVec w) (a : BitVec 1) (b : BitVec 1) :
    p ++ (a ++ b) = p ++ a ++ b := by rw [BitVec.append_assoc]; rfl
theorem fpExp (p : BitVec 1) (a : BitVec 2) (b : BitVec 1) :
    p ++ (a ++ b) = p ++ a ++ b := by rw [BitVec.append_assoc]; rfl

-- The immediate rename registers use an active-low write enable.
theorem forcedHold (a b : Bool) :
    (((a ^^ true) && (b ^^ true)) || (((a ^^ true) && b) ^^ true)) = (a || (b ^^ true)) := by
  cases a <;> cases b <;> rfl

theorem invEnable {α : Type} (r e : Bool) (z d q : α) :
    (bif (r || (e ^^ true)) then (bif (r || e) then z else d) else q) =
    (bif r then z else (bif e then q else d)) := by cases r <;> cases e <;> rfl

theorem invBitEnable (r e d q : Bool) :
    (bif (r || (e ^^ true)) then ((r ^^ true) && (e ^^ true) && d) else q) =
    ((r ^^ true) && (bif e then q else d)) := by cases r <;> cases e <;> rfl

-- I-cache data array address, redirect and response lane selection.
theorem skipMux {α : Type} (a b c : Bool) (x y : α) :
    (bif ((a ^^ true) || b || (c ^^ true)) then x else y) =
    (bif a && (b ^^ true) && c then y else x) := by cases a <;> cases b <;> cases c <;> rfl

theorem priorityMux {α : Type} (a b : Bool) (x y z : α) :
    (bif !a && b then x else (bif a then y else z)) =
    (bif a then y else (bif b then x else z)) := by cases a <;> cases b <;> rfl

theorem gateMux (a b x y : Bool) :
    (bif !a && b then x else (!a && y)) = (!a && (bif b then x else y)) := by
  cases a <;> cases b <;> rfl

theorem laneMux {w : Nat} (x y : BitVec w) (a : Bool) (i j : Nat) (_h : w = 144 ∨ w = 135) :
    (bif a then x else y).extractLsb' i j = (bif a then x.extractLsb' i j else y.extractLsb' i j) := by
  cases a <;> rfl

theorem laneSlice {w : Nat} (x : BitVec w) (i j m n : Nat) (h : m + n ≤ j) :
    (x.extractLsb' i j).extractLsb' m n = x.extractLsb' (i + m) n := by
  ext k hk
  simp [Nat.add_assoc]
  omega

theorem swapPred (a b c : Bool) :
    ((a || (b ^^ true)) && c) = (c && (a || (b ^^ true))) := Bool.and_comm ..

theorem alignWord (a : BitVec 40) :
   (((a ^^^ 1099511627775#40) ||| 7#40) ^^^ 1099511627775#40) =
    a.extractLsb' 3 37 ++ 0#3 := by
  have h : a.extractLsb' 3 37 ++ a.extractLsb' 0 3 = a := extractLsb'_append_extractLsb'
  rw [← h, extractLsb'_append_eq_left]
  change (((a.extractLsb' 3 37 ++ a.extractLsb' 0 3 ^^^ (allOnes 37 ++ allOnes 3)) |||
    (0#37 ++ allOnes 3)) ^^^ (allOnes 37 ++ allOnes 3)) = _
  rw [xor_append, or_append, xor_append]
  simp only [or_zero, or_allOnes, xor_self, xor_assoc, xor_zero]

theorem hiNibble (v : BitVec (1 + 1 + 1 + 1)) (a b c d : BitVec 1) :
    (v ++ a ++ b ++ c ++ d).extractLsb' 4 4 = v := by
  rw [append_assoc (x₁ := v), BitVec.cast_eq, append_assoc (x₁ := v), BitVec.cast_eq, append_assoc (x₁ := v), BitVec.cast_eq]
  exact extractLsb'_append_eq_left

theorem loNibble (v : BitVec (1 + 1 + 1 + 1)) (a b c d : BitVec 1) :
    (v ++ a ++ b ++ c ++ d).extractLsb' 0 4 = a ++ b ++ c ++ d := by
  rw [append_assoc (x₁ := v), BitVec.cast_eq, append_assoc (x₁ := v), BitVec.cast_eq, append_assoc (x₁ := v), BitVec.cast_eq]
  exact extractLsb'_append_eq_right

theorem vectorMux {α : Type} (a b c d : Bool) (u v w x y : α) :
    (bif a && b && (c ^^ true) then u else
     bif a && b && c then v else
     bif a && (b ^^ true) && d then w else
     bif a && (b ^^ true) && (d ^^ true) then x else y) =
    (bif a then (bif b then (bif c then v else u) else (bif d then w else x)) else y) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem alignSix (a : BitVec 40) :
    (((a ^^^ 1099511627775#40) ||| 63#40) ^^^ 1099511627775#40) =
    a.extractLsb' 6 34 ++ 0#6 := by
  simpa only [show (0#34 ++ 0#6) = 0#40 from rfl, or_zero] using align a 0#6

theorem lowOne (x : BitVec 40) :
    x.extractLsb' 2 38 ++ (x.extractLsb' 0 2 ||| 1#2) = x ||| 1#40 := by
  have h : x.extractLsb' 2 38 ++ x.extractLsb' 0 2 = x := extractLsb'_append_extractLsb'
  conv => rhs; rw [← h]
  change _ = (_ ||| (0#38 ++ 1#2))
  rw [or_append, or_zero]

theorem keepTop (x : BitVec 39) (y : BitVec 8) :
    (x &&& (2147483647#31 ++ y)).getLsbD 38 = x.getLsbD 38 := by
  rw [getLsbD_and, getLsbD_append, if_neg (by decide)]
  change (_ && true) = _
  rw [Bool.and_true]

end BoomCoreNormalize
