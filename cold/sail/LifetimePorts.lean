import Lifetime

/-! Lift the local tag and dispatch rules to the complete interval
between a winning issue and a later retirement. No gap length bound. -/
noncomputable section
namespace SailBridge.Lifetime
open Whole RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def entry (u : Stream) (t : Nat) (j : Lane) :=
  let env := (u.cycle t).issue
  select j env.first env.second env.third

def sender (u : Stream) (t : Nat) (j : Lane) (r : Row) (l : Lane) :=
  WindowRTL.targets (output u t) (u.cycle t).ctrl l (WindowRTL.address j r)

def external (u : Stream) (t : Nat) (j : Lane) (r : Row) :=
  WindowRTL.external (RobReach.pins (state u t) (input u t) j) (WindowRTL.address j r)

-- Local interface conditions. An entry's issue tags are the actual
-- dispatch pins at its most recent allocation, even when rows wrap.
structure Linked (u : Stream) (t : Nat) (j : Lane) (r : Row) (l : Lane) : Prop where
  valid : live u t j r
  keep : kept u t j r
  op : ((u.cycle t).exec l).word = ((u.cycle (stamp u j r t)).dispatch j).word
  dest : (grant u t l).dst = cell u t j r
  left : (grant u t l).src = (entry u (stamp u j r t) j).src
  right : (grant u t l).rhs = (entry u (stamp u j r t) j).rhs
  ready1 : ¬pending u t (grant u t l).src
  ready2 : ¬pending u t (grant u t l).rhs

structure Rules (u : Stream) (t : Nat) : Prop where
  pool : Pool u t
  vacant : ∀ j r, fresh u t j r → ¬live u t j r
  release : ∀ j r, live u t j r →
    ¬reserved u t (entry u (stamp u j r t) j).src ∧
    ¬reserved u t (entry u (stamp u j r t) j).rhs
  issue : ∀ j r l, sender u t j r l → Linked u t j r l
  route : ∀ j r, external u t j r →
    live u t j r ∧ ((input u (stamp u j r t)).ops j).kind ≠ 0
  producer : ∀ w ∈ ports u t, w.1 = 1 → pending u t w.2.1
  exclusive : ∀ l, (WindowRTL.writePort (output u t) l).1 = 1 →
    Retirement.survives (WindowRTL.writePort (output u t) l).2.1 (suffix u t l)

def Valid (u : Stream) (limit : Nat) := ∀ n, n < limit → Rules u n

theorem disjoint {u n t} (h : Valid u n) (lt : t ≤ n) : Disjoint u t :=
  unique (fun k hk => (h k (by omega)).pool)

theorem blocked {u t p} (h : Rules u t) (done : ¬pending u t p) :
    Retirement.survives p (ports u t) := by
  intro w member enables equal
  exact done (equal ▸ h.producer w member enables)

theorem interval {u n start stop p} (h : Valid u n) (bound : stop ≤ n)
    (initial : ¬pending u start p)
    (safe : ∀ k, start ≤ k → k < stop → ¬reserved u k p) :
    unchanged u p start stop := by
  intro k lo hi
  apply blocked (h k (by omega))
  induction k with
  | zero =>
    have z : start = 0 := by omega
    subst start; exact initial
  | succ k ih =>
    by_cases same : k+1 = start
    · rw [same]; exact initial
    exact persists (ih (by omega) (by omega)) (safe k (by omega) (by omega))

-- The next registered notice clears the busy equation for exactly the
-- winning ROB address. Killed writers are handled by the producer rule.
theorem noticeClears {u s j r l} (sent : sender u s j r l) :
    clear u (s+1) j r := by
  have hit : WindowRTL.hit (notice u (s+1) l) (WindowRTL.address j r) :=
    (WindowRTL.delivered _ _ _).1.mpr sent
  cases l
  · exact .inr (.inl hit)
  · exact .inr (.inr (.inl hit))
  · exact .inr (.inr (.inr hit))

theorem killed {u : Stream} {s : Nat} {l : Lane}
    (kill : let x := WindowRTL.result (output u s) l
            let c := (u.cycle s).ctrl
            x.oldFlush = 1 ∨ WindowRTL.cancel x c.a ∨
              WindowRTL.cancel x c.b ∨ WindowRTL.cancel x c.c) :
    (notice u (s+1) l).valid ≠ 1 := by
  intro yes
  obtain ⟨⟨_,no,na,nb,nc⟩,_⟩ :=
    (WindowRTL.delivered _ _ (notice u (s+1) l).idx).1.mp
      (show WindowRTL.hit (notice u (s+1) l) _ from ⟨yes,rfl⟩)
  rcases kill with old|a|b|c
  · rw [old] at no; contradiction
  · exact na a
  · exact nb b
  · exact nc c

-- Disallowing allocation to an occupied slot and requiring live delivery
-- rules out both same-edge dispatch alias cases in Whole.classify.
theorem aligned {u n t j s l} (h : Valid u n) (bound : t ≤ n)
    (yes : Whole.fire u t j) (lo : born u t j ≤ s+1) (hi : s+1 < t)
    (hit : active u t j s l) : born u t j < s := by
  have source := (h s (by omega)).issue j (row u t) l hit
  have freshAt : fresh u (born u t j) j (row u t) := ⟨(classify yes).2.1,stamped yes⟩
  have nextValid : live u (s+1) j (row u t) :=
    (step _ _ _ _).mpr ⟨.inr source.valid,source.keep⟩
  have no : born u t j ≠ s := by
    intro e; rw [e] at freshAt
    exact (h s (by omega)).vacant _ _ freshAt source.valid
  have no' : born u t j ≠ s+1 := by
    intro e; rw [e] at freshAt
    exact (h _ (by omega)).vacant _ _ freshAt nextValid
  omega

theorem stableTag {u t j} (yes : Whole.fire u t j) {k}
    (lo : born u t j < k) (hi : k ≤ t) :
    live u k j (row u t) ∧ stamp u j (row u t) k = born u t j :=
  openAt (published yes).1 lo hi

theorem noForeign {u n t j} (h : Valid u n) (bound : t ≤ n)
    (yes : Whole.fire u t j) (kind : (metadata u t j).kind = 0)
    (k : Nat) (lo : born u t j ≤ k) (hi : k < t) : ¬foreign u j t k := by
  intro ext
  have hr := h k (by omega)
  obtain ⟨occupied,different⟩ := hr.route j (row u t) ext
  rcases Nat.eq_or_lt_of_le lo with same|later
  · subst k
    exact hr.vacant j (row u t) ⟨(classify yes).2.1,stamped yes⟩ occupied
  · rw [(stableTag yes later (Nat.le_of_lt hi)).2] at different
    exact different kind

theorem port {u : Stream} {s : Nat} {l : Lane} (g : (grant u s l).valid = 1) :
    (WindowRTL.writePort (output u s) l).1 = 1 ∧
    (WindowRTL.writePort (output u s) l).2.1 = (grant u s l).dst := by
  let r := output u s
  have h := RetireHW.writes r.x.alu r.y.alu r.z.alu l
  have same : select l r.x.alu r.y.alu r.z.alu = (unit u s (file u s) l).alu := by
    cases l <;> rfl
  dsimp only at h
  rw [same] at h
  refine ⟨h.1.mpr ?_,h.2.1.trans ?_⟩
  · have on (k : Lane) (ex : BoomExtra) (w : IntegerHW.Word) (src : Operands.Sources) (p : Cell) :
        (fromFile k ex w src p).valid = 1 ∧ (fromFile k ex w src p).kind = 0 := by
      cases k <;> exact ⟨rfl,rfl⟩
    simp [unit,alu,g,(on _ _ _ _ _).1,(on _ _ _ _ _).2]
  · cases l <;> rfl

theorem matched {u n t j s l c} (h : Valid u n) (bound : t ≤ n)
    (yes : Whole.fire u t j) (lo : born u t j ≤ s+1) (hi : s+1 < t)
    (hit : active u t j s l)
    (left : (entry u (born u t j) j).src = c.tags (a (word u t j)))
    (right : (entry u (born u t j) j).rhs = c.tags (b (word u t j))) :
    Match u c t j s l := by
  have after := aligned h bound yes lo hi hit
  have release (k : Nat) (low : s ≤ k) (high : k < t) := by
    obtain ⟨on,eq⟩ := stableTag yes (k := k) (by omega) (Nat.le_of_lt high)
    have old := (h k (by omega)).release _ _ on
    have keep := (h k (by omega)).pool.spare _ _ on
    unfold cell at keep
    rw [eq] at old keep
    exact And.intro old keep
  have tick := h s (by omega)
  obtain ⟨_,_,op,dest,src,rhs,r1,r2⟩ := tick.issue j (row u t) l hit
  have address := (stableTag yes after (by omega)).2
  unfold cell at dest
  rw [address] at op dest src rhs
  refine ⟨after,op,dest,src.trans left,rhs.trans right,?_,?_,?_,?_⟩
  · apply interval h bound r1
    intro k low high
    rw [src]
    exact (release k low high).1.1
  · apply interval h bound r2
    intro k low high
    rw [rhs]
    exact (release k low high).1.2
  · obtain ⟨en,tagged⟩ := port (won hit).1
    have safe := tick.exclusive l en
    rw [tagged,dest] at safe
    exact safe
  · obtain ⟨valid,which⟩ := stableTag yes (k := s+1) (by omega) (Nat.le_of_lt hi)
    have done := finished (disjoint h (by omega : s+1 ≤ n)) valid (.inr (noticeClears hit))
    unfold cell at done
    rw [which] at done
    exact interval h bound done (fun k low high => (release k (by omega) high).2)

end SailBridge.Lifetime
