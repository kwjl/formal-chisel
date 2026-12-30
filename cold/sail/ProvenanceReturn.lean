import Provenance

/-! The free list can reuse a tag only after an actual return edge.
All 16 branch snapshots and the three delayed ROB ports feed back. -/
namespace SailBridge.Provenance
open FreeList
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
set_option compiler.extract_closed false

def drain (g : Grant) : Mask :=
  bif g.1.getLsbD 0 then 1#100 <<< (0#93 ++ g.2) else 0

def picked (q : State) (b : Tag) : Mask :=
  let s := q.branch
  let bank := s 15 ++ s 14 ++ s 13 ++ s 12 ++ s 11 ++ s 10 ++ s 9 ++ s 8 ++
              s 7 ++ s 6 ++ s 5 ++ s 4 ++ s 3 ++ s 2 ++ s 1 ++ s 0
  (bank >>> (b.setWidth 11 * 100)).extractLsb' 0 100

def returned (q : State) (i : Bus) : Mask :=
  drain q.x ||| drain q.y ||| drain q.z |||
  (bif i.redirect.getLsbD 0 then picked q i.branch else 0) |||
  (bif i.rollback.getLsbD 0 then q.pending else 0)

theorem adjusted (q : State) (i : Bus) :
    (step q i).new.avail = (plain q i).new.avail ||| returned q i := by
  simp only [plain,step,FreeListViews.transition,returned,drain,picked]
  simp

theorem added (v w : Mask) (p : Cell) :
    has (v ||| w) p ↔ has v p ∨ has w p := by
  simp only [has,Mask,Cell]
  bv_decide

theorem restored (q : State) (i : Bus) (p : Cell) (ok : good q p)
    (correct : has (returned q i) p → ¬available q p) :
    good (step q i).new p ∧
      (available (step q i).new p ↔ (available q p ∧ ¬granted q i p) ∨ has (returned q i) p) := by
  have h := update q i p ok
  have unchanged : held (step q i).new p = held (plain q i).new p := rfl
  have extra : has (step q i).new.avail p ↔
      has (plain q i).new.avail p ∨ has (returned q i) p := by
    rw [adjusted,added]
  refine ⟨⟨h.1.1,h.1.2.1,?_⟩,?_⟩
  · rw [unchanged,extra]
    intro old
    rintro (base|put)
    · exact h.1.2.2 old base
    · exact correct put (h.2.mp (.inr old)).1
  · rw [← h.2]
    unfold available
    rw [extra,unchanged]
    exact or_assoc.trans ((or_congr Iff.rfl or_comm).trans or_assoc.symm)


-- Registered deallocations cannot be selected until the second
-- following edge. They are separate from same-edge despeculation.
theorem delayed (q : State) (i : Bus) :
    (step q i).new.x = i.giveA ∧ (step q i).new.y = i.giveB ∧
    (step q i).new.z = i.giveC := by
  exact ⟨rfl,rfl,rfl⟩

theorem bound (m : Mask) (p : Cell) (h : has m p) : p < 100 := by
  simp only [has,Cell,Mask] at *
  bv_decide

structure Clock where
  seed : State
  bus : Nat → Bus

def pool (x : Clock) : Nat → State
  | 0 => (step (step x.seed {} 1).new {}).new
  | t+1 => (step (pool x t) (x.bus t)).new

def vacant (x : Clock) (t : Nat) (p : Cell) := available (pool x t) p
def back (x : Clock) (t : Nat) (p : Cell) := has (returned (pool x t) (x.bus t)) p
def taken (x : Clock) (t : Nat) (p : Cell) := granted (pool x t) (x.bus t) p

-- Same constraint as the free-list's "returning a free register"
-- assertion. A return must not already be in the pool or any holder.
def Healthy (x : Clock) (n : Nat) := ∀ t, t < n → ∀ p, back x t p → ¬vacant x t p

theorem warmPool (x : Clock) (p : Cell) :
    good (pool x 0) p ∧ (vacant x 0 p ↔ 32 ≤ p ∧ p < 100) := by
  have z := resetPool x.seed {} p
  have first := update _ {} p z.1
  have quiet : ¬granted (step x.seed {} 1).new {} p := by simp [granted]
  exact ⟨first.1,first.2.trans ((and_iff_left quiet).trans z.2)⟩

theorem maintained {x : Clock} {n : Nat} (ok : Healthy x n) (t : Nat) (le : t ≤ n) (p : Cell) :
    good (pool x t) p ∧ (vacant x t p → p < 100) := by
  induction t with
  | zero =>
    have z := warmPool x p
    exact ⟨z.1,fun v => (z.2.mp v).2⟩
  | succ t ih =>
    obtain ⟨old,lim⟩ := ih (by omega)
    obtain ⟨new,h⟩ := restored _ _ _ old (ok t le p)
    refine ⟨new,fun v => ?_⟩
    rcases h.mp v with ⟨a,_⟩|b
    · exact lim a
    · exact bound _ _ b

theorem supplies {x : Clock} {n t : Nat} (ok : Healthy x n) (lt : t < n) (p : Cell) :
    vacant x (t+1) p ↔ (vacant x t p ∧ ¬taken x t p) ∨ back x t p :=
  (restored _ _ _ (maintained ok t (Nat.le_of_lt lt) p).1 (ok t lt p)).2

theorem reclaimed {x : Clock} {n a t : Nat} {p : Cell}
    (ok : Healthy x n) (earlier : a < t) (bound : t ≤ n) (use : taken x a p)
    (next : vacant x t p) : ∃ k, a < k ∧ k < t ∧ back x k p := by
  have issued : vacant x a p := by
    rcases use with ⟨_,v⟩|⟨_,v⟩|⟨_,v⟩
    · exact .inr (.inl v)
    · exact .inr (.inr (.inl v))
    · exact .inr (.inr (.inr v))
  induction t with
  | zero => omega
  | succ t ih =>
    rcases (supplies ok bound p).mp next with ⟨was,no⟩|returned
    · have lt : a < t := by
        by_cases eq : t = a
        · subst t; exact False.elim (no use)
        · omega
      obtain ⟨k,l,h,b⟩ := ih lt (by omega) was
      exact ⟨k,l,by omega,b⟩
    · by_cases eq : t = a
      · subst t; exact False.elim (ok a bound p returned issued)
      · exact ⟨t,by omega,by omega,returned⟩

end SailBridge.Provenance
