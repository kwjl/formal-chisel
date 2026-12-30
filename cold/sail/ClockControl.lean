import RobReach
import ClockReturn
import ClockPipe

/-! Check a chain of real ROB snapshots without compiling a second copy of
the three 32-output CIRCT functions. The executable test is proved equivalent
to each next-state bit of the translated RTL. -/
namespace SailBridge.ClockReplay
open RetireHW WindowRTL
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def hitB (p : Port) (i : WindowRTL.Id) := p.valid == 1 && p.idx == i

def nextBusy (j : Lane) (u : Pins) (w : Word) (r : Row) : Bool :=
  let i := address j r
  let matchPort := fun p => hitB p i
  let clear := matchPort u.mem || matchPort u.long || matchPort u.fp || matchPort u.late ||
    matchPort u.ls0 || matchPort u.ls1 || matchPort u.ls2 ||
    matchPort u.x || matchPort u.y || matchPort u.z
  let enq := u.enq == 1 && u.tail == r
  u.state != 3 && !clear && ((enq && u.fence == 0 && u.fencei == 0) || (!enq && bit w r))

theorem nextBit (j : Lane) (u : Pins) (w : Word) (r : Row) :
    nextBusy j u w r = bit (tick j u w) r := by
  rw [Bool.eq_iff_iff,transition]
  have conv (a b : Prop) : (a → ¬b) ↔ (¬a ∨ ¬b) := by by_cases h : a <;> simp [h]
  simp [nextBusy,hitB,clears,external,hit,alloc,or_assoc,and_assoc,conv]

def compareBank (j : Lane) (u : Pins) (w observed : Word) :=
  (List.range 32).all fun n =>
    nextBusy j u w (BitVec.ofNat 5 n) == bit observed (BitVec.ofNat 5 n)

theorem checkedBank (j : Lane) (u : Pins) (w observed : Word) (h : compareBank j u w observed = true) :
    ∀ r : Row, bit observed r = bit (tick j u w) r := by
  intro r
  have test := List.all_eq_true.mp h r.toNat (List.mem_range.mpr r.isLt)
  simp only [BitVec.ofNat_toNat,nextBit,beq_iff_eq] at test
  exact test.symm

-- Retirement is determined only by the sampled control state. Neither
-- function takes the observed retirement signal as input.
def maskOf (r : Rob) : BitVec 3 :=
  let (_,_,_,a,b,c) := packet r
  c ++ b ++ a

private theorem byLane (j : Lane) (x y z : BitVec 1) :
    (z ++ y ++ x).getLsbD (select j 0 1 2) = true ↔ select j x y z = 1 := by
  cases j <;> dsimp only [select] <;> bv_decide

theorem scheduled (r : Rob) (j : Lane) :
    (maskOf r).getLsbD (select j 0 1 2) = true ↔ architectural r j := by
  rw [← (slots r j).2]
  unfold maskOf slot
  generalize packet r = outputs
  obtain ⟨_,_,_,x,y,z⟩ := outputs
  cases j
  · exact byLane .first x y z
  · exact byLane .second x y z
  · exact byLane .third x y z

theorem wbReady (p : Side) (word : BitVec 32) (ctrl : BitVec 12) (value : BitVec 64) :
    (RetireHW.rocket p word ctrl value).1 = 1 ↔
      fire p ∧ (ctrl.getLsbD 5 = true → p.faults = 0) := by
  dsimp only [RetireHW.rocket,RetireViews.retireRocket,fire]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

private def port (x : Nat) : Port := ⟨BitVec.ofNat 1 (x/128), BitVec.ofNat 7 x⟩
private def bank (v b e p : Nat) : Bank :=
  ⟨BitVec.ofNat 32 v,BitVec.ofNat 32 b,BitVec.ofNat 32 e,BitVec.ofNat 32 p⟩


namespace Banks

structure Sample where
  r : Rob
  pins : Lane → Pins
  tail : Row
  branch : BitVec 7
  part : Bit
  hold : Bit
  unique : Lane → Bit
  delay : Bit × Bit × Bit × Bit × Bit
  thrown : Bit

def unpack (d : Nat) (pins : List Nat) : Option Sample := do
  let [branch,part,hold,uniq,cur,prev,alt,both,delayed,thrown] := pins.drop 58 | none
  guard (branch < 128 && uniq < 8 && [part,hold,cur,prev,alt,both,delayed,thrown].all (· < 2))
  let [h,s,b0,b2,stall,miss,av,ab,ae,ap,bv,bb,be,bp,cv,cb,ce,cp,
       tail,f,fi,p0,p1,p2,p3,p4,p5,p6,l0,l1,l2] := pins.take 31 | none
  guard (h < 32 && s < 4 && [b0,b2,stall,miss].all (· < 2) &&
    [av,ab,ae,ap,bv,bb,be,bp,cv,cb,ce,cp].all (· < 2^32) &&
    tail < 32 && d < 8 && f < 8 && fi < 8 && [p0,p1,p2,p3,p4,p5,p6,l0,l1,l2].all (· < 256))
  let r : Rob := ⟨BitVec.ofNat 5 h,BitVec.ofNat 2 s,BitVec.ofNat 1 b0,BitVec.ofNat 1 b2,
    BitVec.ofNat 1 stall,BitVec.ofNat 1 miss,bank av ab ae ap,bank bv bb be bp,bank cv cb ce cp⟩
  let one := fun (k n : Nat) => BitVec.ofNat 1 (k / 2^n)
  let u := fun n => Pins.mk r.state (BitVec.ofNat 5 tail) (one d n) (one f n) (one fi n)
    (port p0) (port p1) (port p2) (port p3) (port p4) (port p5) (port p6) (port l0) (port l1) (port l2)
  let b := BitVec.ofNat 1
  let ix := fun j => select j 0 1 2
  return ⟨r,fun j => u (ix j),BitVec.ofNat 5 tail,BitVec.ofNat 7 branch,b part,b hold,
          fun j => one uniq (ix j), (b cur,b prev,b alt,b both,b delayed),b thrown⟩

def rows (s : Sample) (j : Lane) := select j s.r.a s.r.b s.r.c
def controls (s : Sample) : RobReach.Ctl := ⟨0,s.r.head,s.tail,s.r.state,s.r.missed,s.branch⟩
def enq (s : Sample) (j : Lane) := (s.pins j).enq
def commit (s : Sample) (j : Lane) := (slot s.r j).1
def ptr (s : Sample) := RobReach.drive (controls s) s.part s.hold (enq s) (commit s)
  fun j => (rows s j).valid

def mode (s : Sample) :=
  let f := RobReachViews.mode 0 s.r.state s.r.head s.tail s.delay.2.1 s.delay.2.2.2.1
    (enq s .first) (enq s .second) (enq s .third) (s.unique .first) (s.unique .second) (s.unique .third)
  RobReach.bits s.r.c.valid (RobReach.bits s.r.b.valid (RobReach.bits s.r.a.valid f))

def blocks (s : Sample) := RobReachViews.blocks s.thrown s.delay.1 s.delay.2.2.1 s.delay.2.2.2.2

def regs (s : Sample) :=
  let (a,b,c,d,f) := s.delay
  (a,b,c,d,s.r.block0,f,s.r.block2)

def valid (s : Sample) (j : Lane) :=
  RobReach.tickValid j (controls s) (commit s j) (enq s j) (rows s j).valid

def step (s t : Sample) (j : Lane) :=
  (rows t j).valid == valid s j && compareBank j (s.pins j) (rows s j).busy (rows t j).busy

def init (s : Sample) :=
  (s.r.head,s.tail,s.part,s.r.state,s.r.a.valid,s.r.b.valid,s.r.c.valid) == (0,0,0,0,0,0,0)

def follows (s : Sample) (t : Sample) :=
  let p := ptr s
  (t.r.head,t.tail,t.part,t.r.state,regs t) == (p.head,p.tail,p.part,mode s,blocks s) &&
    step s t .first && step s t .second && step s t .third

def Edge (s t : Sample) :=
  let p := ptr s
  (t.r.head,t.tail,t.part,t.r.state,regs t) = (p.head,p.tail,p.part,mode s,blocks s) ∧
  ∀ j, (rows t j).valid = valid s j ∧
    ∀ i, bit (rows t j).busy i = bit (tick j (s.pins j) (rows s j).busy) i

theorem adjacent (s t : Sample) (ok : follows s t = true) : Edge s t := by
  simp only [follows, Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1.1.1,?_⟩
  intro j
  have yes : step s t j = true := by
    cases j
    · exact ok.1.1.2
    · exact ok.1.2
    · exact ok.2
  obtain ⟨v,b⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨beq_iff_eq.mp v,checkedBank _ _ _ _ b⟩

def samples (pins : String) :=
  ((pins.splitOn "\n").filter (·.startsWith "C ")).mapM fun row => do
    let xs ← ((row.splitOn " ").drop 3).mapM String.toNat?
    let d :: _ :: _ :: rest := xs | none
    unpack d rest

def audit (pins : String) : Bool :=
  match samples pins with
  | some (s :: rest) => init s && ((s::rest).zip rest).all (fun (a,b) => follows a b)
  | _ => false

def Reached (pins : String) :=
  ∃ s rest, samples pins = some (s::rest) ∧
    (s.r.head,s.tail,s.part,s.r.state,s.r.a.valid,s.r.b.valid,s.r.c.valid) = (0,0,0,0,0,0,0) ∧
    ∀ pre a b post, s::rest = pre ++ a::b::post → Edge a b

theorem reaches (pins : String) (h : audit pins = true) : Reached pins := by
  unfold audit at h
  split at h
  · rename_i s rest hs
    obtain ⟨h0,hsucc⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨s,rest,hs,beq_iff_eq.mp h0,?_⟩
    intro pre a b post eq
    have mem (xs : List Sample) (u : Sample) (us : List Sample)
        (e : u::us = xs ++ a::b::post) : (a,b) ∈ ((u::us).zip us) := by
      induction xs generalizing u us with
      | nil => cases e; exact .head _
      | cons x xs ih =>
        cases us with
        | nil => simp at e
        | cons y ys =>
          exact .tail _ (ih _ _ (List.cons.inj e).2)
    exact adjacent _ _ (List.all_eq_true.mp hsucc _ (mem _ _ _ eq))
  · contradiction

end Banks

structure Clock where
  mask : Nat
  bus : Bus := {}
  cache : Option Return := none
  pipe : Option Reach.Pipe := none
  wb : Option Reach.Stage := none
  head : Option Nat := none
  check : Banks.Sample → Bool := Banks.init
  tail : Option Nat := none
  port : Option (Nat × Nat) := none

def boomClock (prev : Clock) (cycle d w : Nat) (pins : List Nat) : Option Clock := do
  let s ← Banks.unpack d pins
  let bus ← stage cycle prev.bus (← returnBus ((pins.drop 31).take 27)) w
  guard (prev.check s)
  return {mask := (maskOf s.r).toNat, bus, head := some s.r.head.toNat, tail := some s.tail.toNat,
          check := Banks.follows s}

def rocketClock (prev : Clock) (w : Nat) (pins : List Nat) : Option Clock := do
  let [valid,xcpt,replay,mem,rocc,wx,csr,inst,data,nack,faults,
       resp,hasData,retry,tag,response,csrData,late,dst,lateData] := pins.take 20 | none
  let snapshot ← ClockPipe.unpack pins
  guard (ClockPipe.follows prev.pipe snapshot)
  let path := Reach.tick snapshot.q snapshot.i
  let b := BitVec.ofNat 1
  let v := BitVec.ofNat 64
  let side : Side := ⟨b valid,b xcpt,b replay,b rocc,b nack,BitVec.ofNat 6 faults,
    b resp,b hasData,b retry,BitVec.ofNat 7 tag,v response,v csrData,b late,BitVec.ofNat 5 dst,v lateData⟩
  let ctrl := BitVec.ofNat 12 (csr*512 + mem*32 + wx*4)
  let (commit,trap,en,addr,value) := RetireHW.rocket side (BitVec.ofNat 32 inst) ctrl (v data)
  guard (trap == 0 && en.toNat == w && path.retire == commit && path.enable == en &&
    (en == 0 || (path.addr == addr && path.data == value)))
  let cache := if resp == 1 && hasData == 1 && retry == 0 then
      some (Return.mk .rocket tag response) else none
  return {mask := path.retire.toNat, cache, pipe := some path.next, wb := some snapshot.q.w,
          port := if en == 1 then some (addr.toNat,value.toNat) else none}

end SailBridge.ClockReplay
