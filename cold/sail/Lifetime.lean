import WholeHistory

/-! Track physical destinations through actual ROB valid, busy, enqueue,
redirect and response transitions. Timestamps label the most recent
allocation, so a recycled ROB index does not identify the old producer. -/
noncomputable section
namespace SailBridge.Lifetime
open Whole RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def live (u : Stream) (t : Nat) (j : Lane) (r : Row) :=
  bit ((state u t).valid j) r = true

def busy (u : Stream) (t : Nat) (j : Lane) (r : Row) :=
  bit ((state u t).busy j) r = true

def fresh (u : Stream) (t : Nat) (j : Lane) (r : Row) :=
  (input u t).enq j = 1 ∧ (state u t).tail = r

def kept (u : Stream) (t : Nat) (j : Lane) (r : Row) :=
  RobReach.keep (state u t) (input u t) j r

def tag (u : Stream) (i : Nat) (j : Lane) := ((input u i).ops j).phys

def cell (u : Stream) (t : Nat) (j : Lane) (r : Row) :=
  tag u (stamp u j r t) j

def clear (u : Stream) (t : Nat) (j : Lane) (r : Row) :=
  WindowRTL.clears (RobReach.pins (state u t) (input u t) j) (WindowRTL.address j r)

-- A completion is already visible at the pins in the cycle *after*
-- the physical write. Its producer can no longer write from that point.
def pending (u : Stream) (t : Nat) (p : Cell) :=
  ∃ j r, live u t j r ∧ busy u t j r ∧ ¬clear u t j r ∧ cell u t j r = p

def reserved (u : Stream) (t : Nat) (p : Cell) :=
  ∃ j, (input u t).enq j = 1 ∧ tag u t j = p

theorem startEmpty (u : Stream) (j : Lane) (r : Row) : ¬live u 0 j r := by
  have z := (RobReach.resetState u.seed u.reset).2.2.2.2.2 j r
  exact fun h => (by decide : false ≠ true) (z.symm.trans h)

theorem step (u : Stream) (t : Nat) (j : Lane) (r : Row) :
    live u (t+1) j r ↔ (fresh u t j r ∨ live u t j r) ∧ kept u t j r := by
  unfold live
  rw [clock]
  exact RobReach.next _ _ _ _

theorem older {u t j r} (valid : live u t j r) : stamp u j r t < t := by
  induction t with
  | zero => exact False.elim (startEmpty _ _ _ valid)
  | succ n ih =>
    rw [stampNext]
    split
    · exact Nat.lt_succ_self _
    · rename_i other
      exact Nat.lt_succ_of_lt (ih (((step _ _ _ _).mp valid).1.resolve_left other))

theorem openAt {u t j r} (valid : live u t j r) {n}
    (lo : stamp u j r t < n) (hi : n ≤ t) :
    live u n j r ∧ stamp u j r n = stamp u j r t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases eq : n = k + 1
    · subst n; exact ⟨valid,rfl⟩
    rw [stampNext] at lo ⊢
    split at lo
    · omega
    · rename_i away
      rw [if_neg away]
      exact ih (((step _ _ _ _).mp valid).1.resolve_left away) lo (by omega)

theorem during {u t j r} (valid : live u t j r) {n}
    (lo : stamp u j r t ≤ n) (hi : n < t) : kept u n j r :=
  ((step _ _ _ _).mp (openAt valid (n := n+1) (by omega) hi).1).2

-- Includes cancellation on the dispatch edge, rollback, simultaneous
-- completion, branch row wrap and same-row younger banks.
theorem cancelled {u n j r} (kill : (state u n).state = 3 ∨
    ((input u n).miss = 1 ∧ RobReach.younger j (state u n).head (input u n).branch r))
    {t} (later : n < t) (valid : live u t j r) : n < stamp u j r t := by
  apply Nat.lt_of_not_ge
  intro stale
  have keep := during valid stale later
  exact kill.elim keep.2.1 keep.2.2.2

theorem published {u t j} (yes : Whole.fire u t j) :
    live u t j (Whole.row u t) ∧ ¬busy u t j (Whole.row u t) := by
  have good := ((slots (rob u t) j).2.mp yes).1.2.2.2.2.2
  have quiet := good.2.1.1
  cases j <;> exact ⟨good.1,fun h => (by decide : false ≠ true) (quiet.symm.trans h)⟩

theorem noReturn {u n j r} (kill : (state u n).state = 3 ∨
    ((input u n).miss = 1 ∧ RobReach.younger j (state u n).head (input u n).branch r))
    {t} (later : n < t) (yes : Whole.fire u t j) (which : Whole.row u t = r) :
    n < born u t j := by
  subst r
  exact cancelled kill later (published yes).1

theorem origin {u t p} (active : pending u (t+1) p) :
    reserved u t p ∨ pending u t p := by
  obtain ⟨j,r,valid,working,_,same⟩ := active
  have cases := ((step _ _ _ _).mp valid).1
  unfold cell at same
  rw [stampNext] at same
  split at same
  · rename_i h; exact .inl ⟨j,h.1,same⟩
  · rename_i away
    unfold busy at working
    rw [clock] at working
    have v := (WindowRTL.transition _ _ _ r).mp working
    have old := v.2.2.resolve_left (fun h => away h.1)
    exact .inr ⟨j,r,cases.resolve_left away,old.2,v.2.1,same⟩

theorem persists {u t p} (done : ¬pending u t p) (away : ¬reserved u t p) :
    ¬pending u (t+1) p := fun h => (origin h).elim away done

-- Local exclusions at the allocation interface, independent of issue,
-- writeback, retirement and any future release of a tag.
structure Pool (u : Stream) (t : Nat) : Prop where
  lanes : ∀ j k, (input u t).enq j = 1 → (input u t).enq k = 1 →
    tag u t j = tag u t k → j = k
  spare : ∀ j r, live u t j r → ¬reserved u t (cell u t j r)

def Disjoint (u : Stream) (t : Nat) :=
  ∀ j r k q, live u t j r → live u t k q → cell u t j r = cell u t k q →
    j = k ∧ r = q

theorem unique {u : Stream} {t : Nat} (pool : ∀ n, n < t → Pool u n) :
    Disjoint u t := by
  induction t with
  | zero => exact fun _ _ _ _ on => False.elim (startEmpty _ _ _ on)
  | succ t ih =>
    intro j r k q a b eq
    obtain ⟨va,_⟩ := (step _ _ _ _).mp a
    obtain ⟨vb,_⟩ := (step _ _ _ _).mp b
    have rules := pool t (Nat.lt_succ_self _)
    unfold cell at eq
    rw [stampNext,stampNext] at eq
    split at eq <;> split at eq
    · rename_i x y
      exact ⟨rules.lanes _ _ x.1 y.1 eq,x.2.symm.trans y.2⟩
    · rename_i x y
      exact False.elim (rules.spare _ _ (vb.resolve_left y) ⟨j,x.1,eq⟩)
    · rename_i x y
      exact False.elim (rules.spare _ _ (va.resolve_left x) ⟨k,y.1,eq.symm⟩)
    · rename_i x y
      exact ih (fun n lt => pool n (by omega)) _ _ _ _ (va.resolve_left x) (vb.resolve_left y) eq

theorem finished {u t j r} (uniq : Disjoint u t) (valid : live u t j r)
    (done : ¬busy u t j r ∨ clear u t j r) : ¬pending u t (cell u t j r) := by
  rintro ⟨k,q,h,b,c,same⟩
  obtain ⟨rfl,rfl⟩ := uniq _ _ _ _ h valid same
  exact done.elim (· b) c

end SailBridge.Lifetime
