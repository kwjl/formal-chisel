import ProvenanceReturn
import LifetimeHistory

/-! Relate registered allocator grants to the three ROB enqueue lanes.
Track live readers, physical destinations and the committed map across
allocation, issue, cancellation, retirement, and actual return edges. -/
noncomputable section
namespace SailBridge.Provenance
open Whole Lifetime Retirement IntegerHW RetireHW Sequence
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def request (x : Clock) (t : Nat) (j : Lane) :=
  let i := x.bus t
  select j i.x i.y i.z

def grantAt (x : Clock) (t : Nat) (j : Lane) :=
  let q := step (pool x t) (x.bus t)
  select j q.a q.b q.c

def Driven (x : Clock) (u : Stream) (t : Nat) :=
  ∀ j, (input u t).enq j = 1 →
    request x t j = 1 ∧ offers (grantAt x t j) (tag u t j)

theorem consumed {x u t} (h : Driven x u t) {j} (en : (input u t).enq j = 1) :
    taken x t (tag u t j) ∧ vacant x t (tag u t j) := by
  have both := h j en
  cases j
  · exact ⟨.inl both,.inr (.inl both.2)⟩
  · exact ⟨.inr (.inl both),.inr (.inr (.inl both.2))⟩
  · exact ⟨.inr (.inr both),.inr (.inr (.inr both.2))⟩

theorem single {x n t} (ok : Healthy x n) (bound : t ≤ n) (j k : Lane) (p : Cell)
    (a : offers (grantAt x t j) p) (b : offers (grantAt x t k) p) : j = k := by
  obtain ⟨ab,bc,_⟩ := (maintained ok t bound p).1
  cases j <;> cases k
  · rfl
  · exact False.elim ((ab a).1 b)
  · exact False.elim ((ab a).2 b)
  · exact False.elim ((ab b).1 a)
  · rfl
  · exact False.elim (bc a b)
  · exact False.elim ((ab b).2 a)
  · exact False.elim (bc b a)
  · rfl

def reads (u : Stream) (a : Nat) (j : Lane) (p : Cell) :=
  (entry u a j).src = p ∨ (entry u a j).rhs = p

def watches (u : Stream) (t : Nat) (p : Cell) :=
  ∃ j r, live u t j r ∧ (cell u t j r = p ∨ reads u (stamp u j r t) j p)

def locked (x : Clock) (u : Stream) (t : Nat) :=
  ∀ p, watches u t p → ¬vacant x t p

def heldMap (x : Clock) (t : Nat) (c : Cursor) :=
  ∀ r, ¬vacant x t (c.tags r)

-- The allocator, unlike a physical-write filter, needs no knowledge
-- of who wins the issue arbitration or which ALU ports overwrite others.
theorem exclusions {x u n t} (ok : Healthy x n) (le : t ≤ n) (old : locked x u t)
    (h : Driven x u t) : Pool u t ∧
    ∀ j r, live u t j r →
      ¬reserved u t (entry u (stamp u j r t) j).src ∧
      ¬reserved u t (entry u (stamp u j r t) j).rhs := by
  have conflict {p} (mem : watches u t p) : ¬reserved u t p := by
    rintro ⟨l,en,rfl⟩
    exact old _ mem (consumed h en).2
  refine ⟨⟨?_,fun j r live => conflict ⟨j,r,live,.inl rfl⟩⟩,?_⟩
  · intro j k a b e
    exact single ok le j k _ (h j a).2 (e.symm ▸ (h k b).2)
  · intro j r yes
    exact ⟨conflict ⟨j,r,yes,.inr (.inl rfl)⟩,conflict ⟨j,r,yes,.inr (.inr rfl)⟩⟩

-- A dispatched reader may use a committed producer, the physical tag
-- of an in-flight instruction, or an intra-packet dependency.
def sourced (u : Stream) (t : Nat) (c : Cursor) (p : Cell) :=
  (∃ r, c.tags r = p) ∨ (∃ j r, live u t j r ∧ cell u t j r = p) ∨ reserved u t p

def Sources (u : Stream) (t : Nat) (c : Cursor) :=
  ∀ j, (input u t).enq j = 1 → ∀ p, reads u t j p → sourced u t c p

-- Return safety refers only to concrete return edges, including
-- delayed ROB returns, rollback and branch deallocation.
def Returns (x : Clock) (u : Stream) (t : Nat) (c : Cursor) :=
  ∀ p, back x t p → ¬watches u (t+1) p ∧ ∀ r, c.tags r ≠ p

theorem routes {u t p} (after : watches u (t+1) p) :
    watches u t p ∨ reserved u t p ∨ ∃ j, (input u t).enq j = 1 ∧ reads u t j p := by
  obtain ⟨j,r,h,watch⟩ := after
  have prev := ((Lifetime.step _ _ _ _).mp h).1
  unfold cell at watch
  rw [stampNext] at watch
  split at watch
  · rename_i en
    rcases watch with write|read
    · exact .inr (.inl ⟨j,en.1,write⟩)
    · exact .inr (.inr ⟨j,en.1,read⟩)
  · rename_i away
    exact .inl ⟨j,r,prev.resolve_left away,watch⟩

theorem advance {x u n t c} (ok : Healthy x n) (lt : t < n) (old : locked x u t)
    (init : heldMap x t c) (h : Driven x u t) (src : Sources u t c)
    (ret : Returns x u t c) :
    locked x u (t+1) ∧ heldMap x (t+1) c ∧ ∀ r, ¬reserved u t (c.tags r) := by
  have removed {p} (take : reserved u t p) : taken x t p := by
    obtain ⟨_,en,rfl⟩ := take
    exact (consumed h en).1
  refine ⟨?_,?_,?_⟩
  · intro p watch openNext
    rcases (supplies ok lt p).mp openNext with ⟨was,remain⟩|put
    · rcases routes watch with active|allocated|⟨j,en,reader⟩
      · exact old _ active was
      · exact remain (removed allocated)
      rcases src j en p reader with ⟨r,rfl⟩|⟨k,r,on,same⟩|allocated
      · exact init r was
      · exact old p ⟨k,r,on,.inl same⟩ was
      · exact remain (removed allocated)
    · exact (ret p put).1 watch
  · intro r openNext
    rcases (supplies ok lt _).mp openNext with ⟨was,_⟩|put
    · exact init _ was
    · exact (ret _ put).2 r rfl
  · rintro r ⟨_,en,e⟩
    exact init _ (e ▸ (consumed h en).2)

theorem publish {x u t c j} (old : locked x u t) (init : heldMap x t c) :
    heldMap x t (after u t c j) := by
  unfold after
  split
  · rename_i yes
    have dest : destination u t j = ((metadata u t j).dst,dst u t j,(metadata u t j).kind) :=
      (classify yes).2.2.1
    intro r
    unfold move
    rw [dest]
    simp only [Whole.transfer,remap]
    split
    · exact init r
    · unfold Operands.install
      split
      · exact old _ ⟨j,Whole.row u t,(published yes).1,.inl rfl⟩
      · exact init r
  · exact init


-- Distinguish the clock a tag enters the free mask from the earlier
-- clock the ROB presents it at one of the three deallocation pins.
def relinquished (x : Clock) (k : Nat) (p : Cell) :=
  let bus := x.bus k
  offers bus.giveA p ∨ offers bus.giveB p ∨ offers bus.giveC p

def cause (x : Clock) (k : Nat) (p : Cell) :=
  let bus := x.bus (k+1)
  let q := pool x (k+1)
  relinquished x k p ∨
  (bus.redirect = 1 ∧ has (picked q bus.branch) p) ∨
  (bus.rollback = 1 ∧ has q.pending p)

theorem originOfReturn {x k p} (hit : back x (k+1) p) : cause x k p := by
  have release (g : FreeList.Grant) : has (drain g) p → offers g p := by
    simp only [has,drain,offers,FreeList.Bit,FreeList.Mask,Cell]
    bv_decide
  have selection (b : FreeList.Bit) (m : FreeList.Mask) :
      has (bif b.getLsbD 0 then m else 0) p → b = 1 ∧ has m p := by
    simp only [has,FreeList.Bit,FreeList.Mask,Cell]
    bv_decide
  simp only [back,returned,added] at hit
  rcases hit with (((a|b)|c)|d)|e
  · exact .inl (.inl (release _ a))
  · exact .inl (.inr (.inl (release _ b)))
  · exact .inl (.inr (.inr (release _ c)))
  · exact .inr (.inl (selection _ _ d))
  · exact .inr (.inr (selection _ _ e))

theorem issuedAgain {x u n a t j l} (ok : Healthy x n) (before : a < t)
    (le : t ≤ n) (first : Driven x u a) (second : Driven x u t)
    (one : (input u a).enq j = 1) (two : (input u t).enq l = 1)
    (same : tag u a j = tag u t l) :
    ∃ k, a ≤ k ∧ k+1 < t ∧ back x (k+1) (tag u a j) ∧ cause x k (tag u a j) := by
  have later := (consumed second two).2
  rw [← same] at later
  obtain ⟨k,lo,hi,put⟩ := reclaimed ok before le (consumed first one).1 later
  cases k with
  | zero => omega
  | succ k => exact ⟨k,by omega,hi,put,originOfReturn put⟩

end SailBridge.Provenance
