import RocketFair
import RocketFairViews

/-! The mixed product's actual four-way Rocket ICache. Read at S1,
advance the registers and observe the response at the next edge. -/
noncomputable section
namespace SailBridge.RocketFair.ICache
open Reach Connected Advance IntegerHW RetireHW RocketLive
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

abbrev Stage := Bit × Bit × Bit × Bit × Bit × Bit × Word × Word × Word × Word × Bit
abbrev Way := BitVec 2
abbrev Flags := BitVec 256

structure Port where
  reset : Bit
  valid : Bit
  kill : Bit
  addr : Word
  bits : Flags
  tags : BitVec 84
  a : BitVec 128
  b : BitVec 128
  c : BitVec 128
  d : BitVec 128

def next (p : Port) (s : Stage) :=
  let (v,h,x,y,z,t,d0,d1,d2,d3,e) := s
  RocketFairViews.lookup p.reset p.valid p.kill p.addr p.bits p.tags p.a p.b p.c p.d
    v h x y z t d0 d1 d2 d3 e

def reply (s : Stage) :=
  let (v,h,x,y,z,t,d0,d1,d2,d3,e) := s
  RocketFairViews.reply v h x y z t d0 d1 d2 d3 e

def present (flags : Flags) (way : Way) (a : Word) :=
  (flags >>> (way ++ a.extractLsb' 6 6)).getLsbD 0

def tag (p : Port) (w : Way) :=
  if w = 0 then p.tags.extractLsb' 0 21 else if w = 1 then p.tags.extractLsb' 21 21
  else if w = 2 then p.tags.extractLsb' 42 21 else p.tags.extractLsb' 63 21

def matchesWay (p : Port) (w : Way) :=
  present p.bits w p.addr && ((tag p w).extractLsb' 0 20 == p.addr.extractLsb' 12 20)

def mask (p : Port) :=
  BitVec.ofBool (matchesWay p 3) ++ BitVec.ofBool (matchesWay p 2) ++
  BitVec.ofBool (matchesWay p 1) ++ BitVec.ofBool (matchesWay p 0)

def lane (p : Port) (w : Way) :=
  let row := if p.addr.extractLsb' 2 2 = 0 then p.a else if p.addr.extractLsb' 2 2 = 1 then p.b
    else if p.addr.extractLsb' 2 2 = 2 then p.c else p.d
  (row >>> (w ++ 0#5)).extractLsb' 0 32

def enabled (p : Port) := p.reset = 0 ∧ p.valid = 1 ∧ p.kill = 0

theorem valid (p : Port) (s : Stage) :
    (reply (next p s)).1 = 1 ↔ enabled p ∧ mask p ≠ 0 := by
  simp only [reply,next,RocketFairViews.reply,RocketFairViews.lookup,enabled,mask,
    matchesWay,present,tag,Flags,Way,Bit,Word]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem data (p : Port) (s : Stage) (w : Way) (ena : enabled p)
    (hit : mask p = 1#4 <<< w) :
    (reply (next p s)).2.1 = lane p w ∧
      (reply (next p s)).2.2 = (tag p w).extractLsb' 20 1 := by
  simp only [reply,next,RocketFairViews.reply,RocketFairViews.lookup,enabled,mask,
    matchesWay,present,tag,lane,Flags,Way,Bit,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem found (p : Port) (w : Way) (bit : present p.bits w p.addr = true)
    (same : (tag p w).extractLsb' 0 20 = p.addr.extractLsb' 12 20) : mask p ≠ 0 := by
  simp only [mask,matchesWay,present,tag,Way,Flags] at *
  bv_decide

structure Beat where
  invalidate : Bit
  canceled : Bit
  count : BitVec 8
  valid : Bit
  opcode : BitVec 3
  size : BitVec 4
  base : Word
  way : Way

def update (p : Port) (b : Beat) :=
  RocketFairViews.refill p.reset b.invalidate b.canceled p.bits b.count b.valid b.opcode b.size
    b.base (b.way.extractLsb' 0 1) (b.way.extractLsb' 1 1)

def finalBeat (p : Port) (b : Beat) :=
  p.reset = 0 ∧ b.invalidate = 0 ∧ b.canceled = 0 ∧ b.count = 1 ∧ b.valid = 1 ∧
  b.opcode.getLsbD 0 = true ∧ b.size = 6

theorem install (p : Port) (b : Beat) (done : finalBeat p b) :
    present (update p b).1 b.way b.base = true ∧ (update p b).2 = 0 := by
  simp only [present,update,RocketFairViews.refill,finalBeat,Bit,Way,Flags] at *
  bv_decide

def quiet (p : Port) (b : Beat) (w : Way) (a : Word) :=
  p.reset = 0 ∧ b.invalidate = 0 ∧ (b.valid = 1 → b.opcode.getLsbD 0 = true →
    b.way ≠ w ∨ b.base.extractLsb' 6 6 ≠ a.extractLsb' 6 6)

theorem stays (p : Port) (b : Beat) (w : Way) (a : Word)
    (bit : present p.bits w a = true) (free : quiet p b w a) :
    present (update p b).1 w a = true := by
  simp only [present,update,RocketFairViews.refill,quiet,Bit,Way,Flags] at *
  bv_decide

-- The wire contract is over physical addresses, SRAM read ports,
-- register transitions and the two ICache output pins. No response
-- equality with an architectural step is assumed.
structure Linked (u : Coupled.Env) (prog : Sequence.Image) where
  p : Nat → Port
  b : Nat → Beat
  s : Nat → Stage
  reset : (reply (s 0)).1 = 0
  regs : ∀ n, s (n+1) = next (p n) (s n)
  flags : ∀ n, (p (n+1)).bits = (update (p n) (b n)).1
  beats : ∀ n, (b (n+1)).count = (update (p n) (b n)).2
  wire : ∀ n, (u.frontend.input n).valid = (reply (s n)).1 ∧
    (u.frontend.input n).data = (reply (s n)).2.1
  rows : ∀ n, let f := (Coupled.atTick u (n+1)).front.f
    f.second = 1 → f.enabled = 1 → enabled (p n) → mask (p n) ≠ 0 →
      ∃ w, mask (p n) = 1#4 <<< w ∧ (tag (p n) w).extractLsb' 20 1 = 0 ∧
        f.b.extractLsb' 0 2 = 0 ∧ (lane (p n) w).extractLsb' 0 2 = 3 ∧
        wordOK prog f.b (lane (p n) w)

variable {u : Coupled.Env} {prog : Sequence.Image} (a : Linked u prog)

include a in
theorem replyAt (n : Nat) :
    (u.frontend.input (n+1)).valid = 1 ↔ enabled (a.p n) ∧ mask (a.p n) ≠ 0 := by
  rw [(a.wire _).1,a.regs,valid]

include a in
theorem image (n : Nat) :
    memory prog (Coupled.atTick u n).front.f (u.frontend.input n) := by
  intro second active ok
  cases n with
  | zero =>
    rw [(a.wire 0).1,a.reset] at ok
    contradiction
  | succ n =>
    obtain ⟨ena,matchTag⟩ := (replyAt a n).mp ok
    obtain ⟨w,one,_,low,full,word⟩ := a.rows n second active ena matchTag
    rw [(a.wire _).2,a.regs,(data _ _ _ ena one).1]
    exact ⟨low,full,word⟩

-- The launch clock may be arbitrarily early. Replacements are
-- permitted after a visit, including on the lookup edge itself.
def Held (n : Nat) (w : Way) :=
  ∃ t < n, finalBeat (a.p t) (a.b t) ∧ (a.b t).way = w ∧
    (a.b t).base.extractLsb' 6 6 = (a.p n).addr.extractLsb' 6 6 ∧
    ∀ j, t < j → j < n → quiet (a.p j) (a.b j) w (a.p n).addr

theorem resident {n w} (held : Held a n w) : present (a.p n).bits w (a.p n).addr = true := by
  obtain ⟨t,lt,done,rfl,set,no⟩ := held
  suffices ∀ j, t < j → j ≤ n → present (a.p j).bits (a.b t).way (a.p n).addr = true from
    this n lt (Nat.le_refl _)
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lo hi
    rw [a.flags]
    by_cases eq : j = t
    · subst j
      have complete := (install _ _ done).1
      unfold present at complete ⊢
      rw [set] at complete
      exact complete
    exact stays _ _ _ _ (ih (by omega) (by omega)) (no _ (by omega) (by omega))

-- If this PC is requested infinitely often, the environment must
-- provide recurrent enabled S1 samples with a matching SRAM tag
-- following a completed refill. No response pin appears in this rule.
def Supply :=
  ∀ pc, mapped prog pc → recurs (lookupAt (Coupled.tile u) u.frontend pc) →
    recurs (fun n => lookupAt (Coupled.tile u) u.frontend pc (n+1) ∧ enabled (a.p n) ∧
      ∃ w, Held a n w ∧ (tag (a.p n) w).extractLsb' 0 20 = (a.p n).addr.extractLsb' 12 20)

theorem service (supply : Supply a) : Served (Coupled.tile u) u.frontend prog := by
  intro pc code visits n
  obtain ⟨t,lower,visit,ena,w,held,same⟩ := supply pc code visits n
  exact ⟨t+1,by omega,visit,(replyAt a t).mpr ⟨ena,found _ _ (resident a held) same⟩⟩

structure Channels (u : Coupled.Env) : Prop where
  profile : RocketLive.ordinary u
  metadata : ∀ n, ordinaryPins (Coupled.atTick u n).front.f (u.frontend.input n)
  side : ∃ s : Nat → PipeRTL.Side,
    (∀ n, (s n).wdiv = 0 ∧ (s n).wvec = 0) ∧
    recurs (fun n => available (s n)) ∧
    ∀ n, (u.external n).stall = interlockAt (Coupled.tile u) s n

include a in
theorem profile (c : Channels u) : Coupled.Profile u prog :=
  ⟨c.profile.1,c.profile.2,c.metadata,image a⟩

theorem fair (c : Channels u) (supply : Supply a) :
    Fair (Coupled.tile u) u.frontend prog := by
  refine ⟨Coupled.boundary (profile a c),?_,service a supply⟩
  obtain ⟨s,ok,rec,link⟩ := c.side
  refine ⟨s,ok,rec,fun n => ?_⟩
  rw [Coupled.drives]
  exact link n

open Coupled in
theorem executes (c : Channels u) (supply : Supply a) (k : Nat)
    (code : region prog (restart u.frontend.boot.vector) k) :
    let m : Sequence.Machine := {Sequence.reset with
      pc := (restart u.frontend.boot.vector).signExtend 64
      reg := Retirement.RocketOperands.read u.file}
    ∃ n z last, count u.seed (bus (tile u)) 0 n = k ∧
      Sequence.run prog k (Sequence.setupState m) = .ok () z ∧ Sequence.StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (atTick u (n+3)).core.rf r = last.reg r :=
  RocketFair.executes (profile a c) (fair a c supply) k code

end SailBridge.RocketFair.ICache
