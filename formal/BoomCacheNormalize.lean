import Std.Tactic.BVDecide

/- The synthesis paths choose opposite polarities for cache selectors,
   different spellings for a disjoint field join, and compact away
   unused bits in the MSHR payload. Show the corresponding identities
   for arbitrary inputs before applying them to the linked cache. -/
namespace BoomCacheNormalize
open BitVec

theorem selectOr {α : Type} (a b : Bool) (x y : α) :
    (bif a || b then x else y) = (bif !a && !b then y else x) := by
  cases a <;> cases b <;> rfl

-- Drop the unused status and exception fields in an RPQ write.
theorem project (a : BitVec 105) (b : BitVec 1) (c : BitVec 2) (d : BitVec 20) (e : BitVec 8) (f : BitVec 5) :
    (a ++ b ++ c ++ d ++ e ++ f).extractLsb' 36 105 ++ (a ++ b ++ c ++ d ++ e ++ f).extractLsb' 0 13 =
      (a ++ e ++ f) := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  split <;> simp_all
  · have k : i - 5 < 8 := by omega
    by_cases h : i < 5 <;> simp (disch := omega) [h, k, BitVec.getLsbD_eq_getElem]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    rw [show 36 + (i - 13) - 5 - 8 - 20 - 2 - 1 = i - 5 - 8 by omega]
    rw [BitVec.getLsbD_eq_getElem (by omega)]

theorem join (x : BitVec 6) (y : BitVec 2) :
    ((x ++ 0#6) ||| ((0#6 ++ y) ++ 0#4)) = x ++ y ++ 0#4 := by
  rw [BitVec.append_assoc, BitVec.append_assoc]
  simp only [BitVec.cast_eq, or_append, or_zero, zero_or]

-- Idempotence across two intervening selector terms after right association.
theorem dedup (a b c d e f g h i j x y : Bool) :
    (a || (b || (c || (d || (e || (f || (g || (h || (i || (j || (x || (y ||
      (a || (b || (c || (d || (e || (f || (g || (h || (i || j))))))))))))))))))))) =
    (a || (b || (c || (d || (e || (f || (g || (h || (i || (j || (x || y))))))))))) := by
  grind

theorem absorbed (x y : Bool) : ((!x && y) || x) = (x || y) := by cases x <;> simp

theorem projectFields (a : BitVec 40) (p : BitVec 64) (q : BitVec 1)
    (b : BitVec 1) (c : BitVec 2) (d : BitVec 20) (e : BitVec 8) (f : BitVec 5) :
    (a ++ p ++ q ++ b ++ c ++ d ++ e ++ f).extractLsb' 36 105 ++
      (a ++ p ++ q ++ b ++ c ++ d ++ e ++ f).extractLsb' 0 13 =
      (a ++ p ++ q ++ e ++ f) :=
  project (a ++ p ++ q) b c d e f

-- The priority encoder only observes the low sixteen bits.
theorem priority (x : BitVec 17) (i : Nat) (h : i < 16) :
    ((x.extractLsb' 0 16) ^^^ BitVec.ofNat 16 65535).getLsbD i = (x ^^^ BitVec.ofNat 17 131071).getLsbD i := by
  change ((x.extractLsb' 0 16) ^^^ BitVec.allOnes 16).getLsbD i = (x ^^^ BitVec.allOnes 17).getLsbD i
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_allOnes, BitVec.getLsbD_allOnes, Nat.zero_add,
    decide_eq_true h, decide_eq_true (show i < 17 by omega), Bool.true_and]

-- Normalize the alternative reset/enable factorizations before reassociating gates.
theorem resetChoice {α : Type} (r en : Bool) (q x z : α) :
  (bif r || en then (bif r || (en ^^ true) then z else x) else q) =
  (bif (r ^^ true) then (bif en then x else q) else z) := by cases r <;> cases en <;> rfl

theorem pick {w : Nat} (p : Bool) (x y : BitVec w) (s l : Nat) :
  BitVec.extractLsb' s l (bif p then x else y) =
    (bif p then BitVec.extractLsb' s l x else BitVec.extractLsb' s l y) := by cases p <;> rfl

theorem resetPos {α : Type} (r en : Bool) (q x z : α) :
  (bif r || en then (bif en && (r ^^ true) then x else z) else q) =
  (bif r then z else (bif en then x else q)) := by cases r <;> cases en <;> rfl

theorem resetBool (r en q x : Bool) :
  (bif r || en then (r ^^ true) && en && x else q) =
  ((r ^^ true) && (bif en then x else q)) := by cases r <;> cases en <;> rfl

-- The native line buffer keeps the two unused bits in each refill beat.
-- Derive projection through either compacted or padded layout.
theorem flatten {w s e l k : Nat} (x : BitVec w) (h : e + l ≤ k) :
  BitVec.extractLsb' e l (BitVec.extractLsb' s k x) = BitVec.extractLsb' (s + e) l x := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb',
    decide_eq_true (show e + i < k by omega), Bool.true_and, Nat.add_assoc]

theorem resetGuard (r en q x : Bool) :
    (bif (r ^^ true) && (en ^^ true) then q else
      (((r ^^ true) && (en ^^ true)) ^^ true) && ((r ^^ true) && en) && x) =
    ((r ^^ true) && (bif en then x else q)) := by cases r <;> cases en <;> rfl

theorem factorDisj (x a b q : Bool) :
    ((x && a) || ((x && b) || q)) = ((x && (a || b)) || q) := by cases x <;> cases a <;> rfl

theorem factorConj (x a b q : Bool) :
    ((x || a) && ((x || b) && q)) = ((x || (a && b)) && q) := by cases x <;> cases a <;> rfl

theorem nestedFalse (x a b : Bool) :
    (bif x then false else (bif a then b else false)) = (!x && (a && b)) := by
  cases x <;> cases a <;> rfl

-- Recover the ordered load/store queue write mux. Each port only wins when
-- the earlier requests are absent. No one-hot assumption is required.
theorem resetPort3 {α : Type} (r a b c : Bool) (x y z q clear : α) :
    (bif (r && a) || (((a ^^ true) && r) && b) ||
          (((b ^^ true) && ((a ^^ true) && r)) ^^ true) || c then
      (bif r && a then x else
        (bif ((a ^^ true) && r) && b then y else
          (bif ((b ^^ true) && ((a ^^ true) && r)) && c then z else clear))) else q) =
    (bif r then (bif a then x else (bif b then y else (bif c then z else q))) else clear) := by
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

theorem hold (a b c q : Bool) :
    (bif a then ((b || c) ^^ true) && q else (c ^^ true) && q) =
    (((a && b) ^^ true) && (c ^^ true) && q) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem resetPort3Bit (r a b c x y z q : Bool) :
    (bif (r && a) || (((a ^^ true) && r) && b) ||
          (((b ^^ true) && ((a ^^ true) && r)) ^^ true) || c then
      (bif r && a then x else
        (bif ((a ^^ true) && r) && b then y else
          ((b ^^ true) && ((a ^^ true) && r)) && c && z)) else q) =
    (r && (bif a then x else (bif b then y else (bif c then z else q)))) := by
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

theorem resetPort4 {α : Type} (r h a b c : Bool) (v x y z q clear : α) :
    (bif (h && r) || (((h ^^ true) && r) && a) || (((a ^^ true) && ((h ^^ true) && r)) && b) ||
          (((b ^^ true) && ((a ^^ true) && ((h ^^ true) && r))) ^^ true) || c then
      (bif h && r then v else (bif ((h ^^ true) && r) && a then x else
        (bif ((a ^^ true) && ((h ^^ true) && r)) && b then y else
          (bif ((b ^^ true) && ((a ^^ true) && ((h ^^ true) && r))) && c then z else clear)))) else q) =
    (bif r then (bif h then v else (bif a then x else (bif b then y else (bif c then z else q)))) else clear) := by
  cases h <;> cases r <;> cases a <;> cases b <;> cases c <;> rfl

theorem grant (a b c : Bool) :
    ((a && (b && ((a && b && c) ^^ true))) || (a && b && c)) =
      ((a && b && c) || (a && (b && ((a && b && c) ^^ true)))) :=
  Bool.or_comm ..
end BoomCacheNormalize
