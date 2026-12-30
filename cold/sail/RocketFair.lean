import RocketReady

/-! Fair instruction service and progress on the coupled integer path.
Both ID resource stalls and S2 retry gaps may be arbitrarily long.
The service assumptions refer only to the cache and resource pins. -/
noncomputable section
namespace SailBridge.RocketFair
open IntegerHW RetireHW Reach Connected Advance RocketLive
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def recurs (p : Nat → Prop) := ∀ n, ∃ t ≥ n, p t

def lookupAt (d : Design) (e : Frontend) (pc : PC) (t : Nat) :=
  let f := (state d e t).f
  f.second = 1 ∧ f.enabled = 1 ∧ f.b = pc

-- Strong fairness only for repeated lookups of the same mapped PC.
-- Requests to other words may interleave. No fixed response deadline.
def Served (d : Design) (e : Frontend) (prog : Sequence.Image) :=
  ∀ pc, mapped prog pc → recurs (lookupAt d e pc) →
    recurs (fun t => lookupAt d e pc t ∧ (e.input t).valid = 1)

structure Fair (d : Design) (e : Frontend) (prog : Sequence.Image) : Prop where
  boundary : Boundary d e prog
  resources : ∃ side : Nat → PipeRTL.Side,
    (∀ n, (side n).wdiv = 0 ∧ (side n).wvec = 0) ∧
    recurs (fun n => available (side n)) ∧
    ∀ n, (bus d n).stall = interlockAt d side n
  cache : Served d e prog

-- No assumption about the other resource bits on a stalled clock.
theorem emptyScore (r : PipeRTL.Registers) (i : Input) (s : PipeRTL.Side)
    (empty : r.score = 0) (ok : Reach.good r.pipe) (units : s.wdiv = 0 ∧ s.wvec = 0) :
    (PipeRTL.wbPins r i s).2.2.2.2 = 0 := by
  simp only [Reach.good,normal,plainX,plainM,integer,PipeRTL.wbPins,PipeRTL.scorePins,
    PipeRTLViews.write,PipeRTL.B,PipeRTL.W,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

variable {d : Design} {e : Frontend} {prog : Sequence.Image}

theorem freeScore (guide : Inputs d prog) {side : Nat → PipeRTL.Side}
    (units : ∀ t, (side t).wdiv = 0 ∧ (side t).wvec = 0) (n : Nat) :
    score d side n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact emptyScore ⟨pipe d n,score d side n,0⟩ _ _ ih (preserved guide n) (units n)

theorem openings (h : Fair d e prog) : recurs (fun n => (bus d n).stall = 0) := by
  obtain ⟨side,units,fair,wire⟩ := h.resources
  intro n
  obtain ⟨t,later,ok⟩ := fair n
  have guide := close h.boundary
  exact ⟨t,later,(wire t).trans (ready ⟨pipe d t,score d side t,0⟩ _ _
    (freeScore guide units t) (preserved guide t) ok)⟩

-- Absence of a retiring instruction eventually silences both
-- redirect sources. It also clears EX and prevents a successful ID.
theorem stationary (h : Boundary d e prog) (n : Nat) (dry : ∀ t ≥ n, absent d t) :
    (clock d e n).req.1 ≠ 1 ∧ cursor d (n+1) = cursor d n ∧ (pipe d n).x.valid ≠ 1 ∧
    ((bus d n).valid = 1 → (bus d n).stall = 1) := by
  have guide := close h
  have facts (t : Nat) (ge : n ≤ t) :
      (bus d t).redirect = 0 ∧ (pipe d t).x.valid ≠ 1 := by
    have red : (bus d t).redirect = 0 :=
      (congrArg Prod.snd (Recovery.redirectWire d.seed d.u d.f d.old d.resp t)).trans
        (Recovery.Witness.noRedirect _ _ _ (dry t ge))
    have mem := (motion _ _ (preserved guide t).1 (guide.stable t)).2.2.2.2.2
    have mute : (tick (pipe d t) (bus d t)).next.m.valid ≠ 1 := dry (t+1) (by omega)
    rw [mem,red] at mute
    exact ⟨red,mute⟩
  obtain ⟨red,x⟩ := facts n (by omega)
  obtain ⟨_,_,_,wb,ex,_⟩ := motion _ _ (preserved guide n).1 (guide.stable n)
  have send : (request (pipe d n) (bus d n) (d.side n)).1 = 0 := by
    rw [(priority _ _ _).1,red,wb]
    rfl
  refine ⟨fun fire => (by decide : (0 : Bit) ≠ 1) (send.symm.trans fire),?_,x,?_⟩
  · rw [follows guide n (aligned guide n),if_neg (dry n (by omega))]
  intro v
  have nx : (tick (pipe d n) (bus d n)).next.x.valid ≠ 1 := (facts (n+1) (by omega)).2
  rw [ex,red,v] at nx
  simpa using nx

-- Once stalled, a valid word remains at the head. Arbitrary other
-- incoming responses, occupancy and prediction inputs are allowed.
theorem retain (h : Boundary d e prog) (n : Nat) (dry : ∀ t ≥ n, absent d t)
    (valid : (bus d n).valid = 1) : (bus d (n+1)).valid = 1 := by
  obtain ⟨no,_,_,wait⟩ := stationary h n dry
  have live := (window h n).1.symm.trans valid
  have ready := ((window h n).2.2.2.2 valid).2.1
  rw [wait valid] at ready
  have flush : (source (state d e n) (clock d e n) 0).reset = 0 := by
    generalize state d e n = a
    generalize clock d e n = k at *
    simp only [Advance.source,fetch,AdvanceViews.front,Bit] at no ⊢
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  have same := (stalled _ _ (stored h n).1.1 live).1
  have head : (state d e (n+1)).q.v0 = 1 := by
    rw [state]
    simp only [edge,ready,flush]
    exact same
  rw [(window h (n+1)).1,offered,present,if_pos head]

theorem silent (h : Fair d e prog) (n : Nat) (dry : ∀ t ≥ n, absent d t) :
    (offered (state d e n) (clock d e n) 0).valid ≠ 1 := by
  intro v
  have held (t) (ge : n ≤ t) : (bus d t).valid = 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
    clear ge
    induction k with
    | zero => exact (window h.boundary n).1.trans v
    | succ k ih => exact retain h.boundary (n+k) (fun j k => dry j (by omega)) ih
  obtain ⟨t,ge,ready⟩ := openings h n
  have stall := (stationary h.boundary t (fun j k => dry j (by omega))).2.2.2 (held t ge)
  exact (by decide : (0 : Bit) ≠ 1) (ready.symm.trans stall)

-- If the queried PC is still owed, three consecutive silent clocks
-- with no S2 access to it are impossible.
theorem missing (h : Fair d e prog) (n : Nat) (dry : ∀ t ≥ n, absent d t)
    (pc : PC) (fixed : cursor d n = pc)
    (response : lookupAt d e pc n → (e.input n).valid = 1) :
    (state d e n).f.second = 0 ∧ (state d e (n+1)).f.retry = 0 ∧
    ((state d e n).f.retry = 0 → (state d e (n+1)).f.second = 1) := by
  obtain ⟨no,_,x,_⟩ := stationary h.boundary n dry
  have m := dry n (by omega)
  have owed := outstanding h.boundary n m x
  have eq : cursor d n = debt d n := by rw [cursor,oldest,if_neg m,if_neg x]
  rw [← eq,fixed] at owed
  exact RocketLive.moves _ _ _ owed no (fun a b c => response ⟨a,b,c⟩) (silent h n dry)

theorem progress (h : Fair d e prog) (n : Nat) (code : mapped prog (cursor d n)) :
    ∃ t > n, (Reach.pins d.seed (bus d) t).retire = 1 := by
  apply Classical.byContradiction
  intro stop
  have dry (t) (ge : n ≤ t) : ∀ j ≥ t, absent d j :=
    fun j hi v => stop ⟨j+1,by omega,(active (close h.boundary) j).trans v⟩
  have fixed (t) (ge : n ≤ t) : cursor d t = cursor d n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
    clear ge
    induction k with
    | zero => rfl
    | succ k ih => exact (stationary h.boundary (n+k) (dry _ (by omega))).2.1.trans ih
  have visits : recurs (lookupAt d e (cursor d n)) := by
    intro k
    apply Classical.byContradiction
    intro never
    let t := n+k
    have miss (j) (ge : t ≤ j) :=
      missing h j (dry j (by omega)) _ (fixed j (by omega)) (fun v => (never ⟨j,by omega,v⟩).elim)
    have clear := (miss t (by omega)).2.1
    have start := (miss (t+1) (by omega)).2.2 clear
    have fail := (miss (t+2) (by omega)).1
    exact (by decide : (0 : Bit) ≠ 1) (fail.symm.trans start)
  obtain ⟨t,ge,seen,served⟩ := h.cache _ code visits n
  have clash := (missing h t (dry t ge) _ (fixed t ge) (fun _ => served)).1
  exact (by decide : (0 : Bit) ≠ 1) (clash.symm.trans seen.1)

theorem prefixCount (h : Fair d e prog) (k t : Nat)
    (area : region prog (cursor d (t+2)) k) :
    ∃ len, count d.seed (bus d) t len = k := by
  induction k generalizing t with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    have one (fuel t : Nat) (code : region prog (cursor d (t+2)) (k+1))
        (scheduled : ∃ j, t+2 < j ∧ j ≤ t+2+fuel ∧ (Reach.pins d.seed (bus d) j).retire = 1) :
        ∃ len, count d.seed (bus d) t len = k+1 := by
      induction fuel generalizing t with
      | zero =>
        obtain ⟨j,l,r,_⟩ := scheduled
        omega
      | succ fuel lo =>
        have guide := close h.boundary
        have pc := follows guide (t+2) (aligned guide (t+2))
        have retired := active guide (t+2)
        by_cases fire : (Reach.pins d.seed (bus d) (t+3)).retire = 1
        · rw [if_pos (retired.symm.trans fire)] at pc
          have rest : region prog (cursor d ((t+1)+2)) k := pc.symm ▸ code.2
          obtain ⟨len,eq⟩ := ih (t+1) rest
          exact ⟨len+1,by rw [count,if_pos fire,eq]⟩
        · rw [if_neg (fun v => fire (retired.trans v))] at pc
          have here : region prog (cursor d ((t+1)+2)) (k+1) := pc.symm ▸ code
          obtain ⟨j,l,r,v⟩ := scheduled
          have ne : j ≠ t+3 := fun eq => fire (eq ▸ v)
          obtain ⟨len,eq⟩ := lo (t+1) here ⟨j,by omega,by omega,v⟩
          exact ⟨len+1,by rw [count,if_neg fire,eq]⟩
    obtain ⟨j,gt,fire⟩ := progress h (t+2) area.1
    exact one j t area ⟨j,gt,by omega,fire⟩

theorem completion (h : Fair d e prog) (k : Nat) (code : region prog d.base k) :
    ∃ n, count d.seed (bus d) 0 n = k := by
  rw [← (Connected.waiting (close h.boundary)).2] at code
  exact prefixCount h k 0 code

open Coupled

theorem executes {w : Env} (h : Profile w prog) (fair : Fair (tile w) w.frontend prog)
    (k : Nat) (code : region prog (restart w.frontend.boot.vector) k) :
    let m : Sequence.Machine := {Sequence.reset with
      pc := (restart w.frontend.boot.vector).signExtend 64
      reg := Retirement.RocketOperands.read w.file}
    ∃ n z last, count w.seed (bus (tile w)) 0 n = k ∧
      Sequence.run prog k (Sequence.setupState m) = .ok () z ∧ Sequence.StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (atTick w (n+3)).core.rf r = last.reg r := by
  obtain ⟨n,rank⟩ := completion fair k code
  have run := Coupled.refines h n
  change count w.seed (bus (tile w)) 0 n = k at rank
  rw [rank] at run
  obtain ⟨z,last,work,state,same⟩ := run
  exact ⟨n,z,last,rank,work,state,same⟩

-- Pair any legally allocated BOOM prefix with a physical Rocket clock
-- derived from service, without specifying a matching Rocket rank cut.
theorem matchBoom {w : Env} {u : Whole.Stream} {n : Nat} {x : Provenance.Clock}
    (alloc : Provenance.Inputs x u n)
    (code : Provenance.program x prog u 0
      (Whole.start ((restart w.frontend.boot.vector).signExtend 64)) (Whole.frames n))
    (h : Profile w prog) (fair : Fair (tile w) w.frontend prog)
    (initial : ∀ r : Retirement.Operands.Reg,
      u.file (r.zeroExtend 7) = Retirement.RocketOperands.read w.file r)
    (area : region prog (restart w.frontend.boot.vector)
      (Whole.scan u 0 (Whole.start ((restart w.frontend.boot.vector).signExtend 64))
        (Whole.frames n)).cursor.n) :
    let out := Whole.scan u 0 (Whole.start ((restart w.frontend.boot.vector).signExtend 64))
      (Whole.frames n)
    ∃ k, count w.seed (bus (tile w)) 0 k = out.cursor.n ∧
      ∀ r, Whole.file u n (out.cursor.tags r) =
        Retirement.RocketOperands.read (atTick w (k+3)).core.rf r := by
  obtain ⟨k,rank⟩ := completion fair _ area
  exact ⟨k,rank,Coupled.agrees alloc code h initial rank.symm⟩

end SailBridge.RocketFair
