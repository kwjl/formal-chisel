import Std

/- A micro-op can have several masks. Within a layer, overlapping
   encodings must agree on the micro-op, regardless of operand bits. -/
namespace IntegerDecode

abbrev Row := Nat × Nat × Nat

def matchesWord (r : Row) (word : Nat) : Prop :=
  word &&& r.2.1 = r.2.2

def valid (r : Row) : Bool :=
  decide (r.2.1 < 2^32) && decide (r.2.2 < 2^32) && (r.2.2 &&& r.2.1) == r.2.2

def Realizable (xs : List Row) : Prop :=
  ∀ r ∈ xs, r.2.1 < 2^32 ∧ ∃ word < 2^32, matchesWord r word

theorem realizable {xs : List Row} (h : xs.all valid) : Realizable xs := by
  intro r hr
  have ok := List.all_eq_true.mp h r hr
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  exact ⟨ok.1.1, r.2.2, ok.1.2, ok.2⟩

def compatible (x y : Row) : Bool :=
  x.1 == y.1 || (x.2.2 &&& y.2.1) != (y.2.2 &&& x.2.1)

def check : List Row → Bool
  | [] => true
  | x :: rest => rest.all (compatible x) && check rest

def Unambiguous (xs : List Row) : Prop :=
  xs.Pairwise (fun x y => ∀ word, matchesWord x word → matchesWord y word → x.1 = y.1)

theorem checked {xs : List Row} (h : check xs) : Unambiguous xs := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [check, Bool.and_eq_true, List.all_eq_true] at h
    refine List.pairwise_cons.mpr ⟨?_, ih h.2⟩
    intro y hy word hx hw
    have ok := h.1 y hy
    unfold matchesWord at hx hw
    unfold compatible at ok
    rw [← hx, ← hw, Nat.and_assoc, Nat.and_assoc, Nat.and_comm x.2.1 y.2.1] at ok
    simpa using ok

end IntegerDecode
