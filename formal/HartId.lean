import Std.Tactic.BVDecide

/-! The elaborator specializes the last theorem to its tile count and ID width.
    This concerns the numerical IDs at the tile boundary. -/
namespace HartId

theorem representable {n w : Nat} (capacity : n ≤ 2^w) (i : Fin n) :
    (BitVec.ofNat w i.val).toNat = i.val := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt capacity)]

theorem distinct {n w : Nat} (capacity : n ≤ 2^w) (i j : Fin n) (different : i ≠ j) :
    BitVec.ofNat w i.val ≠ BitVec.ofNat w j.val := by
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [representable capacity i, representable capacity j] at same
  exact different (Fin.ext same)

end HartId
