import Std

/-!
A circular reorder buffer of arbitrary positive capacity refines a FIFO of
instruction identities. The model takes allocation and retirement handshakes
as inputs. Completion can change other fields in any order. A retiring redirect
reads the old head before flushing the younger entries. A trap flushes without
retiring.
-/

namespace Rob

variable {α : Type}

/-- Storage outside the live window is unconstrained, even after a flush. -/
structure Ring (α : Type) where
  head : Nat
  tail : Nat
  count : Nat
  slots : Nat → α

structure Event (α : Type) where
  push : Option α
  pop : Bool
  flush : Bool

/-- Both handshakes use the occupancy at the start of the cycle. -/
def Allowed (n : Nat) (r : Ring α) (e : Event α) : Prop :=
  (e.push.isSome → r.count < n) ∧ (e.pop → 0 < r.count)

def empty (slots : Nat → α) : Ring α := ⟨0, 0, 0, slots⟩

def enqueue (n : Nat) (r : Ring α) (x : α) : Ring α :=
  { r with tail := (r.tail + 1) % n, count := r.count + 1,
           slots := fun i => if i = r.tail then x else r.slots i }

def dequeue (n : Nat) (r : Ring α) : Ring α :=
  { r with head := (r.head + 1) % n, count := r.count - 1 }

def step (n : Nat) (r : Ring α) (e : Event α) : Ring α :=
  if e.flush then empty r.slots else
    let s := if e.pop then dequeue n r else r
    match e.push with
    | none => s
    | some x => enqueue n s x

def fifoStep (q : List α) (e : Event α) : List α :=
  if e.flush then [] else (if e.pop then q.tail else q) ++ e.push.toList

/-- The first live slot contains the oldest instruction. -/
structure Models (n : Nat) (r : Ring α) (q : List α) : Prop where
  head_lt : r.head < n
  tail_lt : r.tail < n
  bounded : r.count ≤ n
  tail_eq : r.tail = (r.head + r.count) % n
  length_eq : r.count = q.length
  contents : ∀ i (hi : i < q.length), r.slots ((r.head + i) % n) = q[i]

variable {n : Nat} {r : Ring α} {q : List α}

theorem reset (hn : 0 < n) (slots : Nat → α) : Models n (empty slots) [] := by
  exact ⟨hn, hn, Nat.zero_le _, by simp [empty], rfl, by simp⟩

private theorem wrap {i : Nat} (h : i < n + n) :
    i % n = if i < n then i else i - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega : i ≥ n), Nat.mod_eq_of_lt (by omega : i - n < n)]

/-- With a free slot, writing the tail cannot overwrite a live instruction. -/
theorem fresh (h : Models n r q) (free : r.count < n) (i : Nat) (hi : i < q.length) :
    (r.head + i) % n ≠ r.tail := by
  have length := h.length_eq
  have head := h.head_lt
  rw [h.tail_eq, wrap (by omega : r.head + i < n + n),
      wrap (by omega : r.head + r.count < n + n)]
  split <;> split <;> omega

theorem enqueue_refines (h : Models n r q) (free : r.count < n) (x : α) :
    Models n (enqueue n r x) (q ++ [x]) := by
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le _) free
  refine ⟨h.head_lt, Nat.mod_lt _ hn, free, ?_, ?_, ?_⟩
  · change (r.tail + 1) % n = (r.head + (r.count + 1)) % n
    rw [h.tail_eq, Nat.mod_add_mod, Nat.add_assoc]
  · simp [enqueue, h.length_eq]
  · intro i hi
    change (if (r.head + i) % n = r.tail then x else r.slots ((r.head + i) % n)) = _
    by_cases prior : i < q.length
    · rw [if_neg (fresh h free i prior), List.getElem_append_left prior]
      exact h.contents i prior
    · have last : i = q.length := by simp at hi; omega
      subst i
      rw [if_pos (by rw [h.tail_eq, h.length_eq]), List.getElem_append_right (Nat.le_refl _)]
      simp

theorem dequeue_refines (h : Models n r q) (live : 0 < r.count) :
    Models n (dequeue n r) q.tail := by
  have length := h.length_eq
  have hn := Nat.lt_of_lt_of_le live h.bounded
  cases q with
  | nil => simp at length; omega
  | cons x xs =>
    refine ⟨Nat.mod_lt _ hn, h.tail_lt, Nat.le_trans (Nat.sub_le _ _) h.bounded, ?_, ?_, ?_⟩
    · change r.tail = ((r.head + 1) % n + (r.count - 1)) % n
      rw [h.tail_eq, Nat.mod_add_mod, show r.head + 1 + (r.count - 1) = r.head + r.count by omega]
    · simp [dequeue, length]
    · intro i hi
      change r.slots (((r.head + 1) % n + i) % n) = xs[i]
      rw [Nat.mod_add_mod, show r.head + 1 + i = r.head + (i + 1) by omega]
      exact h.contents (i + 1) (Nat.succ_lt_succ hi)

theorem step_refines (h : Models n r q) (e : Event α) (ok : Allowed n r e) :
    Models n (step n r e) (fifoStep q e) := by
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le _) h.head_lt
  cases e with
  | mk push pop flush =>
    cases flush
    · cases push <;> cases pop <;> simp [Allowed, step, fifoStep] at ok ⊢
      · exact h
      · exact dequeue_refines h ok
      · exact enqueue_refines h ok _
      · exact enqueue_refines (dequeue_refines h ok.2)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ok.1) _
    · exact reset hn _

/-- One observation per cycle. A bubble or a non-retiring trap produces none. -/
def retired (r : Ring α) (e : Event α) : Option α :=
  if e.pop then some (r.slots r.head) else none

theorem retired_eq (h : Models n r q) (e : Event α) (ok : Allowed n r e) :
    retired r e = if e.pop then q.head? else none := by
  unfold retired
  split
  · rename_i pop
    have live := ok.2 pop
    rw [h.length_eq] at live
    cases q with
    | nil => simp at live
    | cons x xs =>
      have first := h.contents 0 live
      simp [Nat.mod_eq_of_lt h.head_lt] at first
      simp [first]
  · rfl

def ValidTrace (n : Nat) (r : Ring α) : List (Event α) → Prop
  | [] => True
  | e :: es => Allowed n r e ∧ ValidTrace n (step n r e) es

def observe {σ : Type} (advance : σ → Event α → σ) (read : σ → Event α → Option α)
    (s : σ) : List (Event α) → List (Option α)
  | [] => []
  | e :: es => read s e :: observe advance read (advance s e) es

/-- All finite legal traces preserve the ring invariant and have exactly the
    retirement sequence of the list model, including cycles that flush. -/
theorem trace_refines (h : Models n r q) (es : List (Event α)) (ok : ValidTrace n r es) :
    Models n (es.foldl (step n) r) (es.foldl fifoStep q) ∧
    observe (step n) retired r es =
      observe fifoStep (fun s e => if e.pop then s.head? else none) q es := by
  induction es generalizing r q with
  | nil => exact ⟨h, rfl⟩
  | cons e es ih =>
    obtain ⟨next, rest⟩ := ih (step_refines h e ok.1) ok.2
    exact ⟨next, by rw [observe, observe, retired_eq h e ok.1, rest]⟩

end Rob
