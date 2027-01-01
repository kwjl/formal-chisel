import CIRCTRowLink

/- The normalized HW graph retains padding bits in ten single-lane SRAMs.
   Project only each command's payload. Preserve reset, enables, addresses,
   write order and collisions, even when the physical row is much wider. -/
namespace CIRCTSSA.Private.Commands

variable {n m k total : Nat}

def project (p : BitVec m → BitVec k) (a : Nat) (z : BitVec (m+a+1)) :=
  let pair := z.extractLsb' 1 (m+a)
  Logic.frame a k ((z.extractLsb' 0 1).getLsbD 0)
    (pair.extractLsb' 0 a) (p (pair.extractLsb' a m))

theorem projected (p : BitVec m → BitVec k) (e : Bool) (a : BitVec n) (x : BitVec m) :
    project p n (Logic.frame n m e a x) = Logic.frame n k e a (p x) := by
  cases e
  · simp [project, Logic.frame]
  · simp only [Logic.frame, cond_true, project, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right]
    rfl

def one (p : BitVec m → BitVec k) (a width : Nat) (z : BitVec total) :=
  (project p a (z.extractLsb' 0 (m+a+1))).setWidth width

def three (p : BitVec m → BitVec k) (a width : Nat) (z : BitVec total) :=
  let b := m+a+1
  let t := z.extractLsb' 0 (b+b+b)
  let h := t.extractLsb' b (b+b)
  ((project p a (h.extractLsb' b b)) ++ (project p a (h.extractLsb' 0 b)) ++
    (project p a (t.extractLsb' 0 b))).setWidth width

theorem one_eq (p : BitVec m → BitVec k) (width : Nat) (r e : Bool)
    (a : BitVec n) (x : BitVec m) (fit : m+n+1 ≤ total) :
    one p n width (bif r then BitVec.ofNat total 0 else (Logic.frame n m e a (Logic.identityWord m x)).setWidth total) =
      (bif r then BitVec.ofNat width 0 else (Logic.frame n k e a (p x)).setWidth width) := by
  unfold Logic.identityWord
  cases r
  · simp only [one, cond_false, BitVec.extractLsb'_setWidth_of_le (by simpa using fit :
      0+(m+n+1) ≤ total), BitVec.extractLsb'_eq_self, projected]
  · simp [one, project, Logic.frame]

theorem three_eq (p : BitVec m → BitVec k) (width : Nat) (r : Bool)
    (e₀ : Bool) (a₀ : BitVec n) (x₀ : BitVec m)
    (e₁ : Bool) (a₁ : BitVec n) (x₁ : BitVec m)
    (e₂ : Bool) (a₂ : BitVec n) (x₂ : BitVec m)
    (fit : (m+n+1)+(m+n+1)+(m+n+1) ≤ total) :
    three p n width (bif r then BitVec.ofNat total 0 else
      (Logic.frame n m e₂ a₂ (Logic.identityWord m x₂) ++ Logic.frame n m e₁ a₁ (Logic.identityWord m x₁) ++
        Logic.frame n m e₀ a₀ (Logic.identityWord m x₀)).setWidth total) =
      (bif r then BitVec.ofNat width 0 else
      (Logic.frame n k e₂ a₂ (p x₂) ++ Logic.frame n k e₁ a₁ (p x₁) ++
        Logic.frame n k e₀ a₀ (p x₀)).setWidth width) := by
  unfold Logic.identityWord
  cases r
  · simp only [three, cond_false, BitVec.extractLsb'_setWidth_of_le (by simpa using fit :
      0+((m+n+1)+(m+n+1)+(m+n+1)) ≤ total), BitVec.extractLsb'_eq_self,
      BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right, projected]
  · simp [three, project, Logic.frame]

-- Consume a checked balanced bank tree without unfolding the graph or
-- evaluating its input valuation. No host-computed offsets are accepted
-- without checking every branch down to the indicated terminal field.
theorem left {i : Nat} {x : BitVec m} {y : BitVec n} {v : BitVec k}
    (h : n ≤ i) (t : x.extractLsb' (i-n) k = v) :
    (x ++ y).extractLsb' i k = v := by
  rw [BitVec.extractLsb'_append_eq_of_le h, t]

theorem right {i : Nat} {x : BitVec m} {y : BitVec n} {v : BitVec k}
    (h : i+k ≤ n) (t : y.extractLsb' i k = v) :
    (x ++ y).extractLsb' i k = v := by
  rw [BitVec.extractLsb'_append_eq_of_add_le h, t]

end CIRCTSSA.Private.Commands
