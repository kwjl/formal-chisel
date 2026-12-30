import AtomCounterViews

/-! Replay both private DCache LR/SC controllers and associate decisions
with observed architectural results. No fixed bound in the transition
lemmas. The final witness concerns the two-hart synchronization test. -/
namespace SailBridge.AtomCounter
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev B := BitVec 1
abbrev Line := BitVec 34
abbrev Addr := BitVec 40

structure State where
  count : BitVec 7
  line : Line
  deriving DecidableEq, Repr

-- Eight one-bit cuts in the order of the two hardware bindings.
structure Bus where
  addr : Addr
  a : B
  b : B
  c : B
  d : B
  x : B
  y : B
  z : B
  w : B
  deriving Repr

def step (boom : Bool) (q : State) (p : Bus) (rst : B := 0) : State × B :=
  let f := if boom then AtomCounterViews.boom else AtomCounterViews.rocket
  let r := f q.count q.line rst p.addr p.a p.b p.c p.d p.x p.y p.z p.w
  (⟨r.1,r.2.1⟩,r.2.2)

abbrev valid (q : State) := q.count ≥ 4
def block (p : Bus) := p.addr.extractLsb' 6 34
def sc (boom : Bool) (p : Bus) := if boom then p.b else p.c
def lr (boom : Bool) (p : Bus) := if boom then p.c else p.y
def accepted (boom : Bool) (p : Bus) := if boom then p.d else p.x

theorem reset (boom : Bool) (q : State) (p : Bus) : (step boom q p 1).1.count = 0 := by
  cases boom <;> simp only [step,AtomCounterViews.boom,AtomCounterViews.rocket,
    if_true,if_false,Bool.false_eq_true] <;> bv_decide

-- Idle BOOM tag comparisons can be unknown. At this cut, suppressing
-- them changes neither registered field nor the SC decision.
theorem idle (q : State) (p : Bus) :
    step true q {p with z := p.a &&& p.z} = step true q p := by
  simp only [step,if_true,AtomCounterViews.boom,Prod.mk.injEq,State.mk.injEq]
  bv_decide

theorem decision (boom : Bool) (q : State) (p : Bus) :
    (step boom q p).2 = 1 ↔ sc boom p = 1 ∧ ¬(valid q ∧ q.line = block p) := by
  cases boom <;> simp only [step,sc,valid,block,AtomCounterViews.boom,AtomCounterViews.rocket,
    if_true,if_false,Bool.false_eq_true] <;> bv_decide

-- A foreground DCache access with a live reservation can terminate it
-- even before a conflicting writer appears. Rocket leaves a short tail.
theorem consume (boom : Bool) (q : State) (p : Bus)
    (live : valid q) (touch : p.d = 1) : ¬valid (step boom q p).1 := by
  cases boom <;> simp only [step,valid,AtomCounterViews.boom,AtomCounterViews.rocket,
    if_true,if_false,Bool.false_eq_true] at * <;> bv_decide

-- The Rocket slice cuts the cached miss and valid-hit signals upstream
-- of the counter. Check their joint consistency on every clock.
def legal (boom : Bool) (p : Bus) :=
  decide (boom = true ∨ ((p.d = 1 ∨ (p.x = 0 ∧ p.z = 0)) ∧ (p.z = 0 ∨ p.w = 0)))

theorem acquired (boom : Bool) (q : State) (p : Bus) (pins : legal boom p = true)
    (empty : ¬valid q) (live : valid (step boom q p).1) :
    accepted boom p = 1 ∧ lr boom p = 1 ∧ (step boom q p).1.line = block p ∧
    (step boom q p).1.count = 79 := by
  cases boom <;> simp only [step,valid,legal,decide_eq_true_eq,accepted,lr,block,AtomCounterViews.boom,
    AtomCounterViews.rocket,if_true,if_false,Bool.false_eq_true] at * <;> bv_decide

theorem countdown (boom : Bool) (q : State) (p : Bus) (live : valid q)
    (pins : legal boom p = true) (survived : valid (step boom q p).1) :
    (step boom q p).1.count = q.count - 1 ∧ (step boom q p).1.line = q.line := by
  cases boom <;> simp only [step,valid,legal,decide_eq_true_eq,AtomCounterViews.boom,AtomCounterViews.rocket,
    if_true,if_false,Bool.false_eq_true] at * <;> bv_decide

structure Observation where
  t : Nat
  q : State
  p : Bus
  fail : B
  deriving Repr

def parse (row : String) : Option Observation := do
  let [t,n,l,addr,a,b,c,d,x,y,z,w,r] ← (row.splitOn " ").mapM String.toNat? | none
  guard (n < 128 && l < 2^34 && addr < 2^40 && [a,b,c,d,x,y,z,w,r].all (· < 2))
  let bit := BitVec.ofNat 1
  return ⟨t,⟨BitVec.ofNat 7 n,BitVec.ofNat 34 l⟩,
    ⟨BitVec.ofNat 40 addr,bit a,bit b,bit c,bit d,bit x,bit y,bit z,bit w⟩,bit r⟩

def run (boom : Bool) (q : State) : List Observation → State
  | [] => q
  | e :: tail => run boom (step boom q e.p).1 tail

def replay (boom : Bool) (q : State) (t : Nat) : List Observation → Bool
  | [] => true
  | e :: tail => decide (e.q = q) && e.t == t && e.fail == (step boom q e.p).2 &&
      replay boom (step boom q e.p).1 (t+1) tail

theorem reachable {boom q t xs} (ok : replay boom q t xs = true)
    {pre post : List Observation} {e} (cut : xs = pre ++ e :: post) :
    e.q = run boom q pre ∧ e.t = t + pre.length ∧ e.fail = (step boom e.q e.p).2 := by
  subst xs
  induction pre generalizing t q with
  | nil =>
    simp only [List.nil_append,replay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    exact ⟨ok.1.1.1,ok.1.1.2,by rw [ok.1.1.1]; exact ok.1.2⟩
  | cons a pre ih =>
    have h := ih (Bool.and_eq_true_iff.mp ok).2
    exact ⟨h.1,by rw [h.2.1,List.length_cons]; omega,h.2.2⟩

theorem last (boom : Bool) (q : State) (xs : List Observation) (e : Observation) :
    run boom q (xs ++ [e]) = (step boom (run boom q xs) e.p).1 := by
  induction xs generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

-- Bound the lifetime of any live line, including activities predating
-- the litmus. Every remaining cycle is free of a consuming access.
theorem duration {boom q xs} (empty : ¬valid q)
    (pins : ∀ e ∈ xs, legal boom e.p = true) (live : valid (run boom q xs)) :
    ∃ pre e rest, xs = pre ++ e :: rest ∧ accepted boom e.p = 1 ∧ lr boom e.p = 1 ∧
      (run boom q xs).line = block e.p ∧ (run boom q xs).count.toNat + rest.length = 79 ∧
      ∀ f ∈ rest, f.p.d = 0 := by
  rw [← List.reverse_reverse xs] at pins live ⊢
  generalize xs.reverse = rev at pins live ⊢
  induction rev with
  | nil => exact False.elim (empty live)
  | cons f rev ih =>
    rw [List.reverse_cons] at pins live ⊢
    let ys := rev.reverse
    rw [last] at live ⊢
    have gate := pins f (by simp)
    by_cases active : valid (run boom q ys)
    · obtain ⟨pre,e,rest,cut,a,l,line,age,none⟩ := ih (fun e h => pins e (by simp [h])) active
      have dec := countdown _ _ _ active gate live
      have touched : f.p.d ≠ 1 := fun t => consume _ _ _ active t live
      have idle : f.p.d = 0 := by bv_decide
      refine ⟨pre,e,rest++[f],by rw [cut]; simp,a,l,dec.2.trans line,?_,?_⟩
      · have tick (w : BitVec 7) (h : w ≥ 4) : (w - 1).toNat + 1 = w.toNat := by
          rw [BitVec.toNat_sub]
          have bound : 4 ≤ w.toNat := (BitVec.le_def.mp h)
          have high := w.isLt
          simp only [show (1 : BitVec 7).toNat = 1 from rfl,show 2^7 = (128 : Nat) from rfl]
          omega
        rw [dec.1,List.length_append,List.length_singleton]
        change (run boom q ys).count.toNat + rest.length = 79 at age
        have t := tick _ active
        omega
      · intro g mem
        rcases List.mem_append.mp mem with m|m
        · exact none g m
        · rw [List.mem_singleton.mp m]; exact idle
    · obtain ⟨a,l,eq,n⟩ := acquired _ _ _ gate active live
      exact ⟨ys,f,[],rfl,a,l,eq,by rw [n]; rfl,by simp⟩

-- Every live reservation is explained by an earlier accepted LR. Its
-- line persists and the count strictly decreases across surviving steps.
theorem origin {boom q xs} (empty : ¬valid q)
    (pins : ∀ e ∈ xs, legal boom e.p = true) (live : valid (run boom q xs)) :
    ∃ e ∈ xs, accepted boom e.p = 1 ∧ lr boom e.p = 1 ∧
      (run boom q xs).line = block e.p := by
  obtain ⟨pre,e,rest,cut,a,l,line,_⟩ := duration empty pins live
  exact ⟨e,by rw [cut]; simp,a,l,line⟩

def initial : State := ⟨0,0⟩

-- Every successful SC decision at any cut in a checked trace has a
-- matching, still-live LR, with at most 75 intervening clock edges.
theorem success {boom xs} (ok : replay boom initial 25 xs = true)
    (pins : ∀ e ∈ xs, legal boom e.p = true)
    {front post : List Observation} {e} (cut : xs = front ++ e :: post)
    (store : sc boom e.p = 1) (done : e.fail = 0) :
    ∃ pre r rest, front = pre ++ r :: rest ∧ accepted boom r.p = 1 ∧ lr boom r.p = 1 ∧
      block r.p = block e.p ∧ rest.length ≤ 75 ∧ ∀ f ∈ rest, f.p.d = 0 := by
  obtain ⟨atEdge,_,fail⟩ := reachable ok cut
  have held : valid e.q ∧ e.q.line = block e.p := by
    apply Classical.byContradiction
    intro bad
    have wrong := (decision boom e.q e.p).mpr ⟨store,bad⟩
    rw [fail,wrong] at done
    contradiction
  rw [atEdge] at held
  obtain ⟨pre,r,rest,loc,a,l,line,age,quiet⟩ := duration (q := initial) (xs := front)
    (by decide) (fun f mem => pins f (by rw [cut]; exact List.mem_append_left _ mem)) held.1
  have lo : 4 ≤ (run boom initial front).count.toNat := BitVec.le_def.mp held.1
  exact ⟨pre,r,rest,loc,a,l,line.symm.trans held.2,by omega,quiet⟩

-- Compare every accepted LR or SC with its matching dynamic retirement.
-- BOOM results in this program retire three clocks after the cache
-- decision. Rocket's integer write port is observed on the same edge.
structure Rank where
  t : Nat
  word : Nat
  rd : Nat
  data : Nat
  addr : Nat

def rank (row : String) : Option Rank := do
  let [t,_,_,i,r,d,_,_,a,_,_] ← (row.splitOn " ").mapM String.toNat? | none
  return ⟨t,i,r,d,a⟩

def reservation (e : Rank) := e.word == 0x1002b62f || e.word == 0x18b2b62f

def select (boom : Bool) (e : Observation) :=
  (accepted boom e.p == 1 && (lr boom e.p == 1 || sc boom e.p == 1)) ||
  (decide (valid e.q) && e.p.d == 1)

def paired (boom : Bool) (e : Observation) (r : Rank) (isSC : Bool) :=
  r.t == e.t + (if boom then 3 else 0) && r.addr == e.p.addr.toNat &&
  r.addr == 0x80002000 && r.rd == 12 && accepted boom e.p == 1 &&
  if isSC then
    sc boom e.p == 1 && lr boom e.p == 0 && r.word == 0x18b2b62f && r.data == e.fail.toNat
  else
    sc boom e.p == 0 && lr boom e.p == 1 && r.word == 0x1002b62f &&
    decide (valid (step boom e.q e.p).1)

def lost (boom : Bool) (e : Observation) :=
  decide (valid e.q) && e.p.d == 1 && e.p.addr == 0x80002040 &&
  sc boom e.p == 0 && lr boom e.p == 0 &&
  (step boom e.q e.p).1.count == (if boom then 0 else 3)

def matchRanks (boom : Bool) (hart : Nat) (xs : List Observation) (rs : List Rank) :=
  match hart, xs.filter (select boom), rs.filter reservation with
  | 0, [a,b,c,d,e], [f,g,h,i] =>
    paired boom a f false && paired boom b g true && paired boom c h false &&
    paired boom e i true && b.fail == 0 && lost boom d && e.fail == 1 &&
    e.q.count == 0 && c.t < d.t && d.t < e.t
  | 1, [], [] => true
  | _, _, _ => false

def check (boom : Bool) (hart : Nat) (pins rvfi : String) :=
  match (pins.splitOn "\n").mapM parse, (rvfi.splitOn "\n").mapM rank with
  | some xs, some rs => replay boom initial 25 xs && xs.all (fun e => legal boom e.p) &&
                        matchRanks boom hart xs rs
  | _, _ => false

def Refines (boom : Bool) (hart : Nat) (pins rvfi : String) :=
  ∃ xs rs, (pins.splitOn "\n").mapM parse = some xs ∧
    (rvfi.splitOn "\n").mapM rank = some rs ∧ matchRanks boom hart xs rs = true ∧
    replay boom initial 25 xs = true ∧ (∀ e ∈ xs, legal boom e.p = true) ∧
    ∀ pre e post, xs = pre ++ e :: post →
      e.q = run boom initial pre ∧ e.t = 25 + pre.length ∧
      (e.fail = 1 ↔ sc boom e.p = 1 ∧ ¬(valid e.q ∧ e.q.line = block e.p)) ∧
      (valid e.q → ∃ f ∈ pre, accepted boom f.p = 1 ∧ lr boom f.p = 1 ∧ e.q.line = block f.p)

theorem sound {boom hart pins rvfi} (ok : check boom hart pins rvfi = true) :
    Refines boom hart pins rvfi := by
  unfold check at ok
  split at ok
  next xs rs hx hr =>
    simp only [Bool.and_eq_true,List.all_eq_true] at ok
    refine ⟨xs,rs,hx,hr,ok.2,ok.1.1,ok.1.2,?_⟩
    intro pre e post cut
    obtain ⟨q,t,fail⟩ := reachable ok.1.1 cut
    refine ⟨q,t,by rw [fail]; exact decision _ _ _,?_⟩
    rw [q]
    exact origin (by decide) (fun f mem => ok.1.2 f (by rw [cut]; exact List.mem_append_left _ mem))
  next => contradiction

end SailBridge.AtomCounter
