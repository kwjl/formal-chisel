import StoreBuffer
import Memory

/-! Abstract outstanding reads with explicit identity and invalidation.
A tag can be reassigned, a load can be canceled, and retired writes may
reach RAM between sampling and retirement. -/
noncomputable section
namespace SailBridge.InFlight
open Sequence RVFI
abbrev Key := StoreBuffer.Key
abbrev Data := StoreBuffer.Word
abbrev Tag := Nat
abbrev Table := Tag → Option (Key × Data)

structure Core where
  pc : Data
  regs : BitVec 5 → Data
  q : StoreBuffer.Queue
  table : Table
  known : Key → Prop
  count : Nat

def view (u : Core) : Machine := ⟨u.pc,u.regs,StoreBuffer.read u.q⟩
def start (m : Machine) (known : Key → Prop) : Core :=
  ⟨m.pc,m.reg,⟨m.mem,[]⟩,fun _ => none,known,0⟩
def valid (u : Core) := ∀ t k d, u.table t = some (k,d) → d = StoreBuffer.read u.q k
def sample (u : Core) (t : Tag) (k : Key) : Core :=
  {u with table := fun i => if i = t then some (k,StoreBuffer.read u.q k) else u.table i}
def cancel (u : Core) (kill : Tag → Bool) : Core :=
  {u with table := fun i => if kill i then none else u.table i}

-- An overwritten address invalidates every outstanding copy. A load
-- that uses such a tag must sample it again before retiring.
def invalidate (e : Event) (old : Table) (i : Tag) : Option (Key × Data) :=
  match old i with
  | some (k,d) => if e.wmask ≠ 0 ∧ index e.addr = k then none else some (k,d)
  | none => none

def after (u : Core) (e : Event) : Core :=
  let v := advance (view u) e
  ⟨v.pc, v.reg, StoreBuffer.retire u.q e, invalidate e u.table,
   fun k => u.known k ∨ (e.wmask ≠ 0 ∧ k = index e.addr), u.count+1⟩

inductive Quiet : Core → Core → Prop
  | wait (u) : Quiet u u
  | read (u t k) : Quiet u (sample u t k)
  | discard (u kill) : Quiet u (cancel u kill)
  | drain (u q) : StoreBuffer.Drain u.q q → Quiet u {u with q}

theorem initial (m : Machine) (ks : Key → Prop) : valid (start m ks) := by
  intro _ _ _ h; cases h

theorem quiet {u v : Core} (ok : valid u) (h : Quiet u v) :
    view v = view u ∧ valid v ∧ v.known = u.known ∧ v.count = u.count := by
  cases h with
  | wait => exact ⟨rfl,ok,rfl,rfl⟩
  | read t k =>
    refine ⟨rfl,?_,rfl,rfl⟩
    intro i j d found
    simp only [sample] at found
    split at found
    · cases found; rfl
    · exact ok i j d found
  | discard kill =>
    refine ⟨rfl,?_,rfl,rfl⟩
    intro i j d found
    simp only [cancel] at found
    split at found
    · contradiction
    · exact ok i j d found
  | drain q h =>
    have same := StoreBuffer.stable h
    refine ⟨?_,?_,rfl,rfl⟩
    · simp only [view,same]
    · intro i j d found
      exact (ok i j d found).trans (congrFun same.symm j)

theorem projected (u : Core) (e : Event) :
    view (after u e) = advance (view u) e := by
  have eq := StoreBuffer.commit (view u) u.q e rfl
  simp only [view,after] at *
  rw [eq]

theorem preserved (u : Core) (e : Event) (ok : valid u) : valid (after u e) := by
  intro t k d found
  simp only [after,invalidate] at found
  cases h : u.table t with
  | none => rw [h] at found; contradiction
  | some v =>
    rcases v with ⟨j,x⟩
    rw [h] at found
    dsimp only at found
    split at found
    · contradiction
    · rename_i live
      cases found
      change _ = (view (after u e)).mem _
      rw [projected]
      have old := ok t _ _ h
      by_cases no : e.wmask = 0
      · simpa only [advance,no,true_or,if_true] using old
      · rw [untouched _ _ _ (fun eq => live ⟨no,eq.symm⟩)]
        exact old

theorem invalidate_all (u : Core) (e : Event) (t : Tag) (we : e.wmask ≠ 0) :
    ∀ d, (after u e).table t ≠ some (index e.addr,d) := by
  intro d
  simp only [after,invalidate,we,ne_eq,not_false_eq_true,true_and]
  split
  · split
    · simp
    · rename_i ne
      exact fun eq => ne (congrArg Prod.fst (Option.some.inj eq)).symm
  · simp

end SailBridge.InFlight
