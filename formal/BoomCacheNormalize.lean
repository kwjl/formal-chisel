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
end BoomCacheNormalize
