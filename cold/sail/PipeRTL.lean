import PipeRTLViews
import Interleave

/-! RocketTile memory controls. The request tag is created by the EX
instruction, travels through the actual PTW arbiter, S1 and S2 latches
and returns through the arbiter. No tag match is an input. -/
noncomputable section
namespace SailBridge.PipeRTL
open PipeRTLViews Retirement
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

abbrev B := BitVec 1
abbrev W := BitVec 32
abbrev D := BitVec 64
abbrev R := BitVec 5
abbrev T := BitVec 7
abbrev S := BitVec 2
abbrev Bus := B × B × B × B × T × D

structure Front where
  controls : BitVec 10
  ptw : B
  oldTag : T
  oldCmd : R
  oldSize : S
  oldValid : B

-- The cache's ready computation is independent of its own ready
-- feedback to the arbiter. Use the returned instance pin on the EX side.
def launch (f : Front) (w : W) (cmd : R) (sz : S) :=
  let bit := fun i => f.controls.extractLsb' i 1
  let (_,id,v,tag,c,s) := request 1 1 w 0 cmd sz f.ptw 0
  let (ready,live,t,k,n) := capture 0 (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) (bit 5)
    (bit 6) (bit 7) (bit 8) (bit 9) v tag c s f.oldTag f.oldCmd f.oldSize f.oldValid
  ((request 1 1 w 0 cmd sz f.ptw ready).1,id,live,t,k,n)

def tagOf (w : W) := w.extractLsb' 7 5 ++ 0#1 ++ 1#1

theorem launched (f : Front) (w : W) (cmd : R) (sz : S)
    (fire : (launch f w cmd sz).1 = 1) :
    f.ptw = 0 ∧ launch f w cmd sz = (1,1,1,tagOf w,cmd,sz) := by
  simp only [launch,tagOf,request,capture,B,R,S,Prod.mk.injEq] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

structure Middle where
  ptwKill : B
  kill : B
  nack : B
  grant : B
  cached : B
  uncached : B
  grantData : B
  oldTag : T
  oldSize : S
  oldS2 : T
  oldCmd : R
  oldS2Size : S
  oldStatus : BitVec 3

def transfer (f : Front) (m : Middle) (w : W) (cmd : R) (sz : S) :=
  let (_,id,v,tag,c,s) := launch f w cmd sz
  let (id2,kill) := stageOne id m.ptwKill m.kill
  let bit := fun i => m.oldStatus.extractLsb' i 1
  (id2,PipeRTLViews.advance 0 m.nack m.grant m.cached m.uncached m.grantData v kill tag c s
    m.oldTag m.oldSize m.oldS2 m.oldCmd m.oldS2Size (bit 0) (bit 1) (bit 2))

theorem moved (f : Front) (m : Middle) (w : W) (cmd : R) (sz : S)
    (plain : cmd = 0 ∨ cmd = 1) (fire : (launch f w cmd sz).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) :
    transfer f m w cmd sz =
      (1,1,~~~m.nack,0,if m.nack = 0 then tagOf w else m.oldS2,
       if m.nack = 0 then cmd else m.oldCmd,if m.nack = 0 then sz else m.oldS2Size) := by
  rw [transfer,(launched f w cmd sz fire).2]
  simp only [tagOf,stageOne,PipeRTLViews.advance,B,R,S,Prod.mk.injEq] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Cached, fault-free response, with no uncached reservation for the A channel.
def response (f : Front) (m : Middle) (w : W) (cmd : R) (sz : S) (hit : B) (data : D) : Bus :=
  let (id,v,allow,replay,tag,c,_) := transfer f m w cmd sz
  let (valid,has,r,nack) := finish hit 0 v allow replay 0 0 c 0 0 0 0 0 0
  returnBus id valid has r nack tag data

theorem returned (f : Front) (m : Middle) (w : W) (cmd : R) (sz : S) (hit : B) (data : D)
    (plain : cmd = 0 ∨ cmd = 1) (fire : (launch f w cmd sz).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) (ok : m.nack = 0) :
    response f m w cmd sz hit data =
      (hit,if cmd = 0 then 1 else 0,0,~~~hit,0#1 ++ w.extractLsb' 7 5 ++ 0#1,data) := by
  rw [response,moved f m w cmd sz plain fire live cached]
  simp only [ok,if_true,tagOf,finish,returnBus,B,R,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem rejected (f : Front) (m : Middle) (w : W) (cmd : R) (sz : S) (hit : B) (data : D)
    (plain : cmd = 0 ∨ cmd = 1) (fire : (launch f w cmd sz).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) (bad : m.nack = 1) :
    let b := response f m w cmd sz hit data
    b.1 = 0 ∧ b.2.2.2.1 = 1 := by
  rw [response,moved f m w cmd sz plain fire live cached]
  simp only [bad,finish,returnBus,B,R]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem wrongOwner :
    (returnBus 1 1 1 0 0 13 64).1 = 1 ∧ (ownerFault 1 1 1 0 0 13 64).1 = 0 := by decide

abbrev Write := B × B × R × D × W

-- Cached response at a fault-free WB memory instruction, with arbitrary
-- scoreboard and stale arithmetic output, no simultaneous long-latency port.
def wb (score : W) (w : W) (writes : B) (stale : D) (bus : Bus) : Write :=
  let (valid,has,replay,nack,tag,d) := bus
  PipeRTLViews.write 0 score 1 w 1 writes 0 0 0 0 stale 0 valid has replay nack tag d
    0 0 0 0 0 0 0 0 0 0 0

def effect (file : RocketOperands.File) (pins : Write) :=
  RocketOperands.store file pins.2.1 pins.2.2.1 pins.2.2.2.1

def run (f : Front) (m : Middle) (w : W) (cmd : R) (hit : B) (score : W) (d stale : D) :=
  wb score w (if cmd = 0 then 1 else 0) stale (response f m w cmd 3 hit d)

theorem retryOnMiss (f : Front) (m : Middle) (w : W) (cmd : R) (hit : B) (score : W)
    (d stale : D) (plain : cmd = 0 ∨ cmd = 1) (fire : (launch f w cmd 3).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) :
    let p := run f m w cmd hit score d stale
    p.1 = (hit &&& ~~~m.nack) ∧ (p.1 = 0 → p.2.1 = 0 ∧ p.2.2.2.2 = score) := by
  have casesN : m.nack = 0 ∨ m.nack = 1 := by bv_decide
  rcases casesN with ok|bad
  · rw [run,returned f m w cmd 3 hit d plain fire live cached ok]
    dsimp only [wb,PipeRTLViews.write,B,R,D,W] at *
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  · rw [run]
    have h := rejected f m w cmd 3 hit d plain fire live cached bad
    generalize response f m w cmd 3 hit d = bus at *
    rcases bus with ⟨vs,hv,rp,nk,kt,val⟩
    dsimp only [wb,PipeRTLViews.write,B,R,D,W] at *
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem hitLoad (f : Front) (m : Middle) (w score : W) (d stale : D)
    (fire : (launch f w 0 3).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) (ok : m.nack = 0) :
    let rd := w.extractLsb' 7 5
    run f m w 0 1 score d stale = (1,BitVec.ofBool (rd != 0),~~~rd,d,score) := by
  rw [run,returned f m w 0 3 1 d (.inl rfl) fire live cached ok]
  simp only [wb,PipeRTLViews.write,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem hitStore (f : Front) (m : Middle) (w score : W) (d stale : D)
    (fire : (launch f w 1 3).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) (ok : m.nack = 0) :
    let p := run f m w 1 1 score d stale
    p.1 = 1 ∧ p.2.1 = 0 ∧ p.2.2.2.2 = score := by
  rw [run,returned f m w 1 3 1 d (.inr rfl) fire live cached ok]
  dsimp only [wb,PipeRTLViews.write]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

open InFlight InFlight.Interleave

theorem deliveryLoad (f : Front) (m : Middle) (w score : W) (d stale : D)
    (file : RocketOperands.File) (u : Core)
    (enc : w &&& 0x707f = 0x3003) (low : MemHW.baseVal (view u) w < 0x4000000000)
    (fits : MemHW.loadAddr (view u) w < 0x4000000000)
    (align : (MemHW.loadAddr (view u) w).extractLsb' 0 3 = 0)
    (fire : (launch f w 0 3).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) (ok : m.nack = 0) :
    Delivery u (MemHW.loadEventFrom false (view u) u.count w d) (.rocket file)
      (.rocket (effect file (run f m w 0 1 score d stale))) := by
  rw [MemHW.loadForm _ _ _ _ _ enc low fits align, hitLoad f m w score d stale fire live cached ok]
  have eq : effect file (1,BitVec.ofBool (w.extractLsb' 7 5 != 0),~~~(w.extractLsb' 7 5),d,score) =
      RocketOperands.store file (BitVec.ofBool (w.extractLsb' 7 5 != 0)) (~~~(w.extractLsb' 7 5))
        (Sequence.visible (w.extractLsb' 7 5) d) := by
    by_cases zero : w.extractLsb' 7 5 = 0
    · funext r
      rw [zero]; simp [effect,RocketOperands.store]
    · rw [Sequence.visible,if_neg zero]; rfl
  rw [eq]
  exact .rocket file

theorem deliveryStore (f : Front) (m : Middle) (w score : W) (d stale : D)
    (file : RocketOperands.File) (u : Core)
    (fire : (launch f w 1 3).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0) (ok : m.nack = 0) :
    Delivery u (MemHW.storeEvent false (view u) u.count w) (.rocket file)
      (.rocket (effect file (run f m w 1 1 score d stale))) := by
  have en := (hitStore f m w score d stale fire live cached ok).2.1
  have eq : effect file (run f m w 1 1 score d stale) = RocketOperands.store file 0 31 0 := by
    funext r
    rw [effect,en]; simp [RocketOperands.store]
  rw [eq]
  exact .rocket file

end SailBridge.PipeRTL
