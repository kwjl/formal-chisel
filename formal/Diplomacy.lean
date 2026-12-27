import Std

/-! A crossbar translates a client-local transaction ID by its negotiated
    offset. Prove that truncation at the output port cannot make different
    clients alias when each assigned interval fits and the intervals are
    disjoint. This does not assert routing or protocol correctness. -/
namespace Diplomacy

theorem translated {a n w : Nat} (fits : a + n ≤ 2^w) (i : Fin n) :
    (BitVec.ofNat w (a + i.val)).toNat = a + i.val := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt a) fits)]

theorem disjoint {a n b m w : Nat}
    (ha : a + n ≤ 2^w) (hb : b + m ≤ 2^w)
    (apart : a + n ≤ b ∨ b + m ≤ a) (i : Fin n) (j : Fin m) :
    BitVec.ofNat w (a + i.val) ≠ BitVec.ofNat w (b + j.val) := by
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [translated ha i, translated hb j] at same
  omega

end Diplomacy
