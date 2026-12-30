import RocketFair
noncomputable section
namespace SailBridge.RocketFair.Delayed
open IntegerHW RetireHW Reach Connected Advance RocketLive Coupled
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def paused := {RocketLive.Example.ports with extra := 0x5028}

theorem stop (r : PipeRTL.Registers) (i : Input) :
    (PipeRTL.hazards r i paused).1 = 1 := by
  simp only [PipeRTL.hazards,paused,RocketLive.Example.ports,PipeRTLViews.decode,
    a,b,d]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Service signals are indexed by different clocks. Resource openings
-- are indexed by wall clock, hits by each PC's own visit number.
structure Policy where
  run : Nat → Bool
  hit : PC → Nat → Bool
  devices : recurs (fun t => run t = true)
  memory : ∀ pc, recurs (fun k => hit pc k = true)

structure Frame where
  snap : Snapshot
  visits : PC → Nat

def requestAt (s : Frame) (pc : PC) :=
  let f := s.snap.front.f
  f.second = 1 ∧ f.enabled = 1 ∧ f.b = pc

def advance (s : Frame) (pc : PC) :=
  if s.snap.front.f.second = 1 ∧ s.snap.front.f.enabled = 1 ∧ s.snap.front.f.b = pc
  then s.visits pc + 1 else s.visits pc

variable (w : Env) (prog : Sequence.Image) (p : Policy)

def drive (frames : Nat → Frame) : Env :=
  let source := fun t =>
    let s := frames t
    let pc := s.snap.front.f.b
    let r := hit prog pc (w.frontend.input t).prediction
    {r with valid := if p.hit pc (s.visits pc) then r.valid else 0}
  {w with
    external := fun t => {w.external t with stall := if p.run t then 0 else 1}
    frontend := {w.frontend with input := source}}

def frames : Nat → Frame
  | 0 => ⟨atTick w 0,fun _ => 0⟩
  | n+1 =>
    let f := frames n
    ⟨Coupled.step (drive w prog p (fun _ => f)) f.snap n,advance f⟩

def machine := drive w prog p (frames w prog p)

theorem fixed (n : Nat) :
    atTick (machine w prog p) n = (frames w prog p n).snap := by
  induction n with
  | zero => rfl
  | succ n ih => rw [atTick,ih]; rfl

theorem profile (h : RocketLive.ordinary w) : Profile (machine w prog p) prog := by
  refine ⟨h.1,fun n => h.2 n,?_,?_⟩
  · intro n _ _
    simp only [machine,drive,hit]
    split <;> simp
  · intro n _ _ valid
    rw [fixed] at *
    simp only [machine,drive,hit] at valid ⊢
    split
    · rename_i m
      exact ⟨m.1,m.2.choose_spec⟩
    · split at valid <;> simp at valid

def visits (pc : PC) (n : Nat) := (frames w prog p n).visits pc

theorem firstVisit (pc : PC) (n : Nat)
    (available : recurs (fun t => requestAt (frames w prog p t) pc)) :
    ∃ t ≥ n, requestAt (frames w prog p t) pc ∧ visits w prog p pc t = visits w prog p pc n := by
  obtain ⟨m,ge,req⟩ := available n
  suffices ∀ k t, t ≤ m → m ≤ t + k →
      ∃ j ≥ t, requestAt (frames w prog p j) pc ∧ visits w prog p pc j = visits w prog p pc t
      from this m n ge (by omega)
  intro k
  induction k with
  | zero =>
    intro t lo hi
    have eq : t = m := by omega
    exact ⟨m,lo,req,by rw [eq]⟩
  | succ k ih =>
    intro t lo hi
    by_cases yes : requestAt (frames w prog p t) pc
    · exact ⟨t,Nat.le_refl _,yes,rfl⟩
    have ne : t ≠ m := by intro e; rw [e] at yes; exact yes req
    obtain ⟨j,le,atK,eq⟩ := ih (t+1) (by omega) (by omega)
    refine ⟨j,by omega,atK,eq.trans ?_⟩
    change advance (frames w prog p t) pc = _
    exact if_neg yes

theorem numbered (pc : PC)
    (available : recurs (fun t => requestAt (frames w prog p t) pc)) (start k : Nat) :
    ∃ t ≥ start, requestAt (frames w prog p t) pc ∧
      visits w prog p pc t = visits w prog p pc start + k := by
  induction k with
  | zero => exact firstVisit w prog p pc start available
  | succ k ih =>
    obtain ⟨t,ge,req,number⟩ := ih
    obtain ⟨j,gt,atJ,same⟩ := firstVisit w prog p pc (t+1) available
    have step : visits w prog p pc (t+1) = visits w prog p pc t + 1 := by
      change advance (frames w prog p t) pc = _
      exact if_pos req
    exact ⟨j,by omega,atJ,by omega⟩

theorem served :
    Served (tile (machine w prog p)) (machine w prog p).frontend prog := by
  intro pc ok requests n
  have link (t : Nat) : lookupAt (tile (machine w prog p)) (machine w prog p).frontend pc t ↔
      requestAt (frames w prog p t) pc := by
    simp only [lookupAt,Coupled.front,fixed,requestAt]
  have all : recurs (fun t => requestAt (frames w prog p t) pc) := by
    intro k
    obtain ⟨t,ge,req⟩ := requests k
    exact ⟨t,ge,(link t).mp req⟩
  obtain ⟨k,ge,answer⟩ := p.memory pc (visits w prog p pc n)
  obtain ⟨t,le,seen,num⟩ := numbered w prog p pc all n (k - visits w prog p pc n)
  refine ⟨t,le,(link t).mpr seen,?_⟩
  have count : (frames w prog p t).visits pc = k := by
    change visits w prog p pc t = _
    omega
  simp only [machine,drive,seen.2.2,count,answer,if_true]
  rw [hit,dif_pos ok]

def port (n : Nat) := if p.run n then RocketLive.Example.ports else paused

theorem fair (h : RocketLive.ordinary w) :
    Fair (tile (machine w prog p)) (machine w prog p).frontend prog := by
  have guide := Coupled.boundary (profile w prog p h)
  have ok (n : Nat) : (port p n).wdiv = 0 ∧ (port p n).wvec = 0 := by
    unfold port; split <;> decide
  refine ⟨guide,⟨port p,ok,?_,?_⟩,served w prog p⟩
  · intro n
    obtain ⟨t,ge,opening⟩ := p.devices n
    refine ⟨t,ge,?_⟩
    simp only [port,opening,if_true]
    unfold RocketLive.available RocketLive.Example.ports
    decide
  intro n
  let d := tile (machine w prog p)
  have stall : (bus d n).stall = if p.run n then 0 else 1 := by
    unfold d
    rw [Coupled.drives]
    rfl
  change (bus d n).stall = interlockAt d (port p) n
  rw [stall]
  unfold interlockAt
  cases hbit : p.run n
  · simp only [port,hbit,if_false,Bool.false_eq_true]
    exact (stop _ _).symm
  · simp only [port,hbit,if_true]
    exact (ready _ _ _ (freeScore (close guide) ok n) (preserved (close guide) n)
      (by unfold RocketLive.available RocketLive.Example.ports; decide)).symm

-- Unbounded family of cold starts. Wall clocks and visit counts can
-- have completely different thresholds, including zero.
def cold (startup : Nat) (misses : PC → Nat) : Policy where
  run t := decide (startup ≤ t)
  hit pc k := decide (misses pc ≤ k)
  devices n := ⟨n+startup,by omega,decide_eq_true (by omega)⟩
  memory pc n := ⟨n+misses pc,by omega,decide_eq_true (by omega)⟩

theorem executes (base : RocketLive.ordinary w) (k : Nat)
    (code : region prog (restart w.frontend.boot.vector) k) :
    let u := machine w prog p
    let m : Sequence.Machine := {Sequence.reset with
      pc := (restart w.frontend.boot.vector).signExtend 64
      reg := Retirement.RocketOperands.read w.file}
    ∃ n z last, count w.seed (bus (tile u)) 0 n = k ∧
      Sequence.run prog k (Sequence.setupState m) = .ok () z ∧ Sequence.StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (atTick u (n+3)).core.rf r = last.reg r :=
  RocketFair.executes (profile w prog p base) (fair w prog p base) k code

end SailBridge.RocketFair.Delayed
