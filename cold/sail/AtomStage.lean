import AtomSchedule
import AtomStageViews

/-! S2 cuts upstream of the reservation controllers. Both the control
fields and the 64-bit architectural SC response are computed from the
product's DCache logic. -/
namespace SailBridge.AtomStage
open AtomCounter AtomSchedule
open AtomOrder (Event Kind)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

structure Input where
  addr : Addr
  cmd : BitVec 5
  size : BitVec 2
  sign : B
  enabled : B
  hit : B
  data : BitVec 128
  -- BOOM
  mode : BitVec 3
  priorNack : B
  wb : B
  respond : B
  ready : B
  secondary : B
  tag : B
  -- Rocket
  uncached : B
  cacheable : B
  replay : B
  waiting : B
  probe : B

structure Output where
  bus : Bus
  reply : B
  data : BitVec 64

def stage (boom : Bool) (q : AtomCounter.State) (p : Input) : Output :=
  if boom then
    let (n,l,s) := AtomStageViews.latch p.priorNack
    let (read,write,gate,normal,nack,v,d) := AtomStageViews.boom q.count q.line p.addr
      p.cmd p.size p.sign p.mode p.enabled n l s p.wb p.respond p.data p.hit p.ready p.secondary
    ⟨⟨p.addr,p.enabled,write,read,gate,normal,p.hit,p.tag,nack⟩,v,d⟩
  else
    let (read,write,gate,miss,v,d) := AtomStageViews.rocket q.count q.line p.addr
      p.cmd p.size p.sign p.uncached p.cacheable p.replay (p.data.extractLsb' 0 64) p.hit p.enabled
    ⟨⟨p.addr,p.waiting,p.probe,write,p.enabled,gate,read,miss,p.hit⟩,v,d⟩

def fire (b : Bool) (q : AtomCounter.State) (p : Input) := accepted b (stage b q p).bus = 1

theorem coherentCuts (b : Bool) (q : AtomCounter.State) (p : Input) :
    AtomCounter.legal b (stage b q p).bus = true := by
  cases b <;> simp only [stage,AtomCounter.legal,decide_eq_true_eq,if_true,if_false,
    Bool.false_eq_true,AtomStageViews.boom,AtomStageViews.rocket,AtomStageViews.latch] <;> bv_decide

theorem decoder (b : Bool) (q : AtomCounter.State) (p : Input) (yes : fire b q p) :
    (stage b q p).bus.d = 1 ∧
    (lr b (stage b q p).bus = 1 ↔ p.cmd = 6) ∧
    (sc b (stage b q p).bus = 1 ↔ p.cmd = 7) := by
  cases b <;> simp only [fire,accepted,lr,sc,stage,if_true,if_false,Bool.false_eq_true,
    AtomStageViews.boom,AtomStageViews.rocket,AtomStageViews.latch] at * <;> bv_decide

-- On SC, response formatting nulls every payload bit before inserting
-- the failure bit. No constraint on the data RAM word is needed.
theorem result (b : Bool) (q : AtomCounter.State) (p : Input) (yes : fire b q p)
    (cmd : p.cmd = 7) (route : b = true → p.respond = 1 ∧ p.hit = 1) :
    (stage b q p).reply = 1 ∧
    (stage b q p).data = ((step b q (stage b q p).bus).2.zeroExtend 64) := by
  cases b <;> simp only [fire,accepted,stage,if_true,if_false,Bool.false_eq_true,
    step,AtomCounterViews.boom,AtomCounterViews.rocket,
    AtomStageViews.boom,AtomStageViews.rocket,AtomStageViews.latch] at * <;> bv_decide

structure Probe where
  prober : B
  afterGrant : BitVec 3
  ackWait : B
  ackAddr : BitVec 32
  grant : B
  s1 : B
  s2 : B
  addr : BitVec 32
  metaBusy : B
  release : B

def readyB (boom : Bool) (q : AtomCounter.State) (p : Probe) :=
  if boom then AtomStageViews.boomProbe q.count p.prober
  else AtomStageViews.rocketProbe q.count p.afterGrant p.ackWait p.ackAddr p.grant
    p.s1 p.s2 p.addr p.metaBusy p.release

theorem blocks (b : Bool) (q : AtomCounter.State) (p : Probe) (live : valid q) : readyB b q p = 0 := by
  cases b <;> simp only [readyB,valid,if_true,if_false,Bool.false_eq_true,
    AtomStageViews.boomProbe,AtomStageViews.rocketProbe] at * <;> bv_decide

-- A ticket supplies the identity, rank and source operand. Its address,
-- transfer size, command and destination result all come from S2.
structure Ticket where
  hart : Nat
  rank : Nat
  clock : Nat
  operand : BitVec 64

def kind (cmd : BitVec 5) : Kind :=
  if cmd = 6 then .lr else if cmd = 7 then .sc else
  match cmd with
  | 1 => .store
  | 4 => .amo 1
  | 8 => .amo 0
  | 9 => .amo 4
  | 10 => .amo 8
  | 11 => .amo 12
  | 12 => .amo 16
  | 13 => .amo 20
  | 14 => .amo 24
  | 15 => .amo 28
  | _ => .load

def ordinary (cmd : BitVec 5) :=
  [0,1,4,6,7,8,9,10,11,12,13,14,15].contains cmd

theorem scCommand : ∀ cmd, kind cmd = .sc ↔ cmd = 7 := by decide

abbrev Inputs := Nat → Input

def pins (b : Tiles) (q : File) (i : Inputs) : Pins :=
  fun h => (stage (b h) (q h) (i h)).bus

def observe (b : Tiles) (q : File) (i : Inputs) (t : Ticket) : Event :=
  let p := i t.hart
  ⟨t.hart,t.rank,t.clock,p.addr.zeroExtend 64,p.size,kind p.cmd,t.operand,
    if p.cmd = 1 then 0 else (stage (b t.hart) (q t.hart) p).data⟩

theorem sameLine (b : Tiles) (q : File) (i : Inputs) (t : Ticket) :
    line (observe b q i t) = block (pins b q i t.hart) := by
  unfold pins
  cases tag : b t.hart <;> simp only [stage,block,if_true,if_false,Bool.false_eq_true,line,observe]
  all_goals bv_decide

-- This cut serializes accepted accesses. It still needs a correspondence
-- with dynamic instructions and coherent permissions from the system.
structure Edge (b : Tiles) (slot : Slots) (q : File) (i : Inputs) (req : Option Ticket)
    (owner : Nat → Nat → Prop) : Prop where
  selected : ∀ h, fire (b h) (q h) (i h) ↔ ∃ t, req = some t ∧ t.hart = h
  profile : ∀ t, req = some t → ordinary (i t.hart).cmd = true
  fixed : ∀ t, req = some t → ((i t.hart).cmd = 6 ∨ (i t.hart).cmd = 7) →
    target slot (observe b q i t)
  routed : ∀ t, req = some t → b t.hart = true →
    (i t.hart).respond = 1 ∧ (i t.hart).hit = 1
  shared : ∀ e, target slot e → valid (q e.hart) → (q e.hart).line = line e →
    ∀ k, k < width e.size → owner e.hart (e.addr.toNat + k)
  exclusive : ∀ t, req = some t → ∀ x, RVWMO.covers (AtomOrder.effect (observe b q i t)) x = true →
    ∀ h, owner h x → t.hart = h

variable {b : Tiles} {slot : Slots} {q : File} {i : Inputs}
  {req : Option Ticket} {owner : Nat → Nat → Prop}

theorem connected (edge : Edge b slot q i req owner) :
    Link b slot q (pins b q i) (req.map (observe b q i)) owner := by
  refine ⟨fun h => coherentCuts _ _ _,?_,?_,edge.shared,?_,?_⟩
  · intro h take read
    obtain ⟨t,atT,ht⟩ := (edge.selected h).mp take
    subst h
    have cmd := (decoder _ _ _ take).2.1.mp read
    refine ⟨observe b q i t,by rw [atT]; rfl,rfl,?_,sameLine _ _ _ _,edge.fixed t atT (.inl cmd)⟩
    change kind (i t.hart).cmd = .lr
    rw [cmd]
    rfl
  · intro e occurs _
    obtain ⟨t,atT,rfl⟩ := Option.map_eq_some_iff.mp occurs
    exact (decoder _ _ _ ((edge.selected t.hart).mpr ⟨t,atT,rfl⟩)).1
  · intro e occurs x write h has
    obtain ⟨t,atT,rfl⟩ := Option.map_eq_some_iff.mp occurs
    exact edge.exclusive t atT x write h has
  · intro e occurs cond
    obtain ⟨t,atT,rfl⟩ := Option.map_eq_some_iff.mp occurs
    have cmd : (i t.hart).cmd = 7 := (scCommand _).mp cond
    have yes := (edge.selected t.hart).mpr ⟨t,atT,rfl⟩
    refine ⟨edge.fixed t atT (.inr cmd),sameLine _ _ _ _,(decoder _ _ _ yes).2.2.mpr cmd,?_⟩
    have h := (result _ _ _ yes cmd (edge.routed t atT)).2
    change (if (i t.hart).cmd = 1 then 0 else
      (stage (b t.hart) (q t.hart) (i t.hart)).data).toNat = _
    rw [if_neg (by rw [cmd]; decide), h]
    simp [observe,pins]
    omega

-- An SC result of zero prevents any simultaneous B acceptance at
-- that tile, including a B targeting a different address.
theorem wonLive {t : Ticket} (edge : Edge b slot q i (some t) owner)
    (yes : AtomOrder.success (observe b q i t) = true) : valid (q t.hart) := by
  let e := observe b q i t
  have port : Link b slot q (pins b q i) (some e) owner := connected edge
  simp only [AtomOrder.success,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨_,_,op,value⟩ := port.result e rfl yes.1
  apply Classical.byContradiction
  intro gone
  have off : ¬(valid (q e.hart) ∧ (q e.hart).line = block (pins b q i e.hart)) :=
    fun h => gone h.1
  have fail := (decision _ _ _).mpr ⟨op,off⟩
  have zero : e.result = 0 := yes.2
  rw [zero,fail] at value
  contradiction

theorem exclusion {t : Ticket} (edge : Edge b slot q i (some t) owner)
    (yes : AtomOrder.success (observe b q i t) = true) (probe : Probe) :
    readyB (b t.hart) (q t.hart) probe = 0 :=
  blocks _ _ _ (wonLive edge yes)

-- Union of all sequences starting with B ready and containing no
-- accepted LR. Even a new LR on the B-ready edge is excluded.
inductive SinceProbe (boom : Bool) : AtomCounter.State → Prop where
  | start {s : AtomCounter.State} (probe : Probe) (ready : readyB boom s probe = 1) :
      SinceProbe boom s
  | clock {s : AtomCounter.State} (past : SinceProbe boom s) (p : Input)
      (noLR : fire boom s p → p.cmd ≠ 6) :
      SinceProbe boom (step boom s (stage boom s p).bus).1

theorem expired {boom : Bool} {s : AtomCounter.State} (history : SinceProbe boom s) : ¬valid s := by
  induction history with
  | start probe ready =>
    intro live
    rw [blocks _ _ _ live] at ready
    contradiction
  | clock past p noLR old =>
    intro live
    obtain ⟨a,r,_,_⟩ := acquired _ _ _ (coherentCuts _ _ _) old live
    exact noLR a ((decoder _ _ _ a).2.1.mp r)

theorem window {t : Ticket} (edge : Edge b slot q i (some t) owner)
    (yes : AtomOrder.success (observe b q i t) = true) :
    ¬SinceProbe (b t.hart) (q t.hart) := fun h => expired h (wonLive edge yes)

-- One more online step, using S2 pins and a ticket as the observation.
-- The prehistory need not have used the same instruction or hart.
variable {init m : RVWMO.RAM} {r : Ranks} {pre : List Event}

theorem stall (path : Path b slot init q m r pre)
    (edge : Edge b slot q i none owner) :
    Path b slot init (tick b q (pins b q i)) m r pre :=
  path.stall (connected edge)

theorem admission {t : Ticket} (path : Path b slot init q m r pre)
    (edge : Edge b slot q i (some t) owner) (fresh : r t.hart ≤ t.rank)
    (shape : AtomOrder.well (observe b q i t) = true)
    (aligned : Sequence.aligned (observe b q i t).addr (observe b q i t).size = true)
    (response : AtomOrder.reads (observe b q i t) = true →
      RVWMO.test m (AtomOrder.sample (observe b q i t)) = true) :
    let e := observe b q i t
    Path b slot init (tick b q (pins b q i)) (RVWMO.update m (AtomOrder.effect e))
      (mark r e) (pre ++ [e]) ∧
    AtomOrder.check Event.rank init (pre ++ [e]) = true ∧
    (AtomOrder.success e = true → ∃ a lr mid, AtomOrder.Pair init pre e a lr mid) := by
  let e := observe b q i t
  have link : Link b slot q (pins b q i) (some e) owner := connected edge
  have next := path.issue link fresh shape aligned response
  exact ⟨next, AtomSchedule.order next, fun win =>
    AtomSchedule.pair (pre := pre) (post := []) next rfl win⟩

end SailBridge.AtomStage
