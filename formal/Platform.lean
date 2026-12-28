import Std

/- Each assigned range consists of a base and a length. A linear scan of
   sorted ranges certifies pairwise separation and capacity. -/
namespace Platform

def valid (capacity : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | lo, (a, n) :: rest =>
    decide (lo ≤ a ∧ 0 < n ∧ a + n ≤ capacity) && valid capacity (a + n) rest

def Separate (w : Nat) (xs : List (Nat × Nat)) : Prop :=
  (∀ x ∈ xs, x.1 + x.2 ≤ 2^w) ∧
    xs.Pairwise (fun x y => x.1 + x.2 ≤ y.1)

private theorem bounds {c lo : Nat} {xs : List (Nat × Nat)} (h : valid c lo xs) :
    (∀ x ∈ xs, lo ≤ x.1 ∧ x.1 + x.2 ≤ c) ∧
    xs.Pairwise (fun x y => x.1 + x.2 ≤ y.1) := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨a, n⟩
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, hp⟩ := ih h.2
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h.1.1, h.1.2.2⟩
      · exact ⟨Nat.le_trans (Nat.le_trans h.1.1 (Nat.le_add_right a n)) (hb x hx).1, (hb x hx).2⟩
    · exact List.pairwise_cons.mpr ⟨fun y hy => (hb y hy).1, hp⟩

theorem checked {w : Nat} {xs : List (Nat × Nat)} (h : valid (2^w) 0 xs) : Separate w xs :=
  ⟨fun x hx => ((bounds h).1 x hx).2, (bounds h).2⟩

end Platform
