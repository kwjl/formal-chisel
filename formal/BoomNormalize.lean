import Std.Tactic.BVDecide

/- Word-level rules for the two elaborations of the predictor write
   packets. Check only the small masks by enumeration. All index, tag
   and mux rewrites are valid for arbitrary input data and use ordinary
   equality proofs, with no SAT oracle. -/
namespace BoomNormalize
open BitVec

theorem mask (x : BitVec 4) (b : Bool) :
    (x &&& BitVec.replicate 4 (BitVec.ofBool b)) = (bif b then x else 0#4) := by
  revert x b
  decide +kernel

theorem cmp (x : BitVec 4) (b : Bool) :
    ((BitVec.ofBool b ++ x) == 0#5) = ((b || x != 0#4) ^^ true) := by
  revert x b
  decide +kernel

theorem maskR (x : BitVec 4) (b : BitVec 1) :
    (BitVec.replicate 4 b &&& x) = (bif b.getLsbD 0 then x else 0#4) := by
  revert x b
  decide +kernel

theorem foldSlice {w hi lo start : Nat} (x : BitVec w) (v : BitVec lo) :
    x.extractLsb' (start + lo) hi ++ (x.extractLsb' start lo ^^^ v) =
      x.extractLsb' start (hi + lo) ^^^ (0#hi ++ v) := by
  rw [← extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := start + lo) rfl, xor_append, xor_zero]
theorem foldWord {hi lo : Nat} (x : BitVec (hi + lo)) (v : BitVec lo) :
    x.extractLsb' lo hi ++ (x.extractLsb' 0 lo ^^^ v) =
      x ^^^ (0#hi ++ v) := by
  simpa only [extractLsb'_eq_self, Nat.zero_add] using foldSlice (hi := hi) (start := 0) x v
theorem foldBit {hi : Nat} (x : BitVec (hi + 1)) (v : Bool) :
    x.extractLsb' 1 hi ++ BitVec.ofBool (x.getLsbD 0 ^^ v) =
      x ^^^ (0#hi ++ BitVec.ofBool v) := by
  rw [← foldWord, ← ofBool_xor_ofBool]
  have h : BitVec.ofBool (x.getLsbD 0) = x.extractLsb' 0 1 := by
    ext i hi'
    have : i = 0 := by omega
    subst i
    simp [BitVec.getElem_extractLsb']
  rw [h]

theorem join {w hi lo start top : Nat} (x : BitVec w) (v : BitVec lo) (h : top = start + lo) :
    x.extractLsb' top hi ++ (x.extractLsb' start lo ^^^ v) =
      x.extractLsb' start (hi + lo) ^^^ (0#hi ++ v) := h.symm ▸ foldSlice x v

theorem flipped {α : Type} (b : Bool) (x y : α) :
    (bif (b ^^ true) then x else y) = (bif b then y else x) := by cases b <;> rfl

theorem oneEq (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl

theorem joinTag {w hi lo start top : Nat} (x : BitVec w) (v : BitVec lo) (b : BitVec 1)
    (h : top = start + lo) :
    b ++ x.extractLsb' top hi ++ (x.extractLsb' start lo ^^^ v) =
      (b ++ (x.extractLsb' start (hi + lo) ^^^ (0#hi ++ v))).cast (Nat.add_assoc ..).symm := by
  rw [← join x v h]
  exact BitVec.append_assoc ..
end BoomNormalize
