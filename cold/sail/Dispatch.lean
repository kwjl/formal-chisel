import Issue

/-! Reachability of the three BOOM dispatch selectors. The bank
contents, availability and dispatched payloads can change at each step. -/
namespace SailBridge.Issue
open IssueViews
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def phase (q : System) := q.sels 0 ++ q.sels 1 ++ q.sels 2

def cycle (q : System) :=
  phase q = 0b001010100 ∨ phase q = 0b010100001 ∨ phase q = 0b100001010

theorem rotation (q : System) (e : Env) :
    (e.reset = 1 → phase (step q e) = 0b001010100) ∧
    (e.reset = 0 →
      (phase q = 0b001010100 → phase (step q e) = 0b010100001) ∧
      (phase q = 0b010100001 → phase (step q e) = 0b100001010) ∧
      (phase q = 0b100001010 → phase (step q e) = 0b001010100)) := by
  simp [phase,step,route,rotateHW]
  bv_decide

theorem nextCycle (q : System) (e : Env) (ok : cycle q) (low : e.reset = 0) :
    cycle (step q e) := by
  obtain ⟨a,b,c⟩ := (rotation q e).2 low
  rcases ok with l|m|r
  · exact .inr (.inl (a l))
  · exact .inr (.inr (b m))
  · exact .inl (c r)

theorem reachable (q : System) (e : Env) (es : List Env) (reset : e.reset = 1) :
    cycle (es.foldl step (step q e)) := by
  have start : cycle (step q e) := .inl ((rotation q e).1 reset)
  generalize step q e = u at *
  induction es generalizing u with
  | nil => exact start
  | cons x xs ih =>
    apply ih
    rcases BitVec.eq_zero_or_eq_one x.reset with low|high
    · exact nextCycle u x start low
    · exact .inl ((rotation u x).1 high)

def column (w : Route) (s : Nat) := w.sent 2 s ++ w.sent 1 s ++ w.sent 0 s
def rowMask (w : Route) (r : Nat) := w.sent r 2 ++ w.sent r 1 ++ w.sent r 0
def one (v : BitVec 3) := v &&& (v-1) = 0

def available (q : System) (s : Nat) :=
  (q.banks 2).ready s ++ (q.banks 1).ready s ++ (q.banks 0).ready s

def handshake (q : System) (e : Env) (s : Nat) (v : B) :=
  let w := route q e
  let sent := column w s
  let ready := available q s
  (v = 1 → sent = q.sels s) ∧
  one sent ∧ (sent ≠ 0 ↔ v = 1) ∧
    (sent &&& ready ≠ 0 ↔ v = 1 ∧ w.ready s = 1)

theorem routing (q : System) (e : Env) (h : cycle q) :
    let w := route q e
    one (rowMask w 0) ∧ one (rowMask w 1) ∧ one (rowMask w 2) ∧
    handshake q e 0 e.first.valid ∧ handshake q e 1 e.second.valid ∧
    handshake q e 2 e.third.valid := by
  simp [cycle,phase,handshake,available,column,rowMask,one,route,rotateHW] at *
  bv_decide

-- Every selector visits all three banks in any three observations
-- with no intervening reset. A stalled bank need not accept its offer.
theorem visits (q : System) (e f : Env) (ok : cycle q)
    (hi : e.reset = 0) (hj : f.reset = 0) :
    let u := step q e
    let v := step u f
    phase q ||| phase u ||| phase v = 0b111111111 ∧
    phase q &&& phase u = 0 ∧ phase u &&& phase v = 0 ∧ phase v &&& phase q = 0 := by
  obtain ⟨a,b,c⟩ := (rotation q e).2 hi
  obtain ⟨d,g,h⟩ := (rotation (step q e) f).2 hj
  dsimp only
  rcases ok with r|r|r
  · rw [r,a r,g (a r)]; decide
  · rw [r,b r,h (b r)]; decide
  · rw [r,c r,d (c r)]; decide

theorem allRoutes (old : System) (r : Env) (es : List Env) (reset : r.reset = 1)
    (e : Env) :
    let q := es.foldl step (step old r)
    let w := route q e
    one (rowMask w 0) ∧ one (rowMask w 1) ∧ one (rowMask w 2) ∧
    handshake q e 0 e.first.valid ∧ handshake q e 1 e.second.valid ∧
    handshake q e 2 e.third.valid :=
  routing _ e (reachable old r es reset)

def validAt (e : Env) : Nat → B
  | 0 => e.first.valid
  | 1 => e.second.valid
  | _ => e.third.valid

theorem offer (q : System) (e : Env) (ok : cycle q) (s : Nat) (small : s < 3)
    (live : validAt e s = 1) (matchReady : q.sels s &&& available q s ≠ 0) :
    (route q e).ready s = 1 := by
  have pins : handshake q e s (validAt e s) := by
    obtain ⟨_,_,_,a,b,c⟩ := routing q e ok
    have cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  obtain ⟨eq,_,_,accept⟩ := pins
  rw [eq live] at accept
  exact (accept.mp matchReady).2

theorem coverage (q u v : System) (s : Nat) (small : s < 3)
    (h : phase q ||| phase u ||| phase v = 0b111111111) :
    q.sels s ||| u.sels s ||| v.sels s = 7 := by
  unfold phase at h
  have cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> bv_decide

theorem meets (a b c p q r : BitVec 3) (all : a ||| b ||| c = 7)
    (always : p &&& q &&& r ≠ 0) : a &&& p ≠ 0 ∨ b &&& q ≠ 0 ∨ c &&& r ≠ 0 := by
  bv_decide

-- A lane offered at all three observations sees ready at least once
-- if at least one bank is continuously ready for that lane.
theorem withinThree (q : System) (ok : cycle q) (e f g : Env) (s : Nat) (small : s < 3)
    (hi : e.reset = 0) (hj : f.reset = 0)
    (a : validAt e s = 1) (b : validAt f s = 1) (c : validAt g s = 1) :
    let u := step q e
    let v := step u f
    available q s &&& available u s &&& available v s ≠ 0 →
      (route q e).ready s = 1 ∨ (route u f).ready s = 1 ∨ (route v g).ready s = 1 := by
  intro u v always
  have all := coverage q u v s small (visits q e f ok hi hj).1
  have ou := nextCycle q e ok hi
  rcases meets _ _ _ _ _ _ all always with l|m|r
  · exact .inl (offer q e ok s small a l)
  · exact .inr (.inl (offer u f ou s small b m))
  · exact .inr (.inr (offer v g (nextCycle u f ou hj) s small c r))

end SailBridge.Issue
