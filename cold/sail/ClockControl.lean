import WindowRTL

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

structure Clock where
  mask : Nat
  head : Option Nat := none
  check : Rob → Bool := fun _ => true
  port : Option (Nat × Nat) := none

private def port (x : Nat) : Port := ⟨BitVec.ofNat 1 (x/128), BitVec.ofNat 7 x⟩
private def bank (v b e p : Nat) : Bank :=
  ⟨BitVec.ofNat 32 v,BitVec.ofNat 32 b,BitVec.ofNat 32 e,BitVec.ofNat 32 p⟩

def boomClock (check : Rob → Bool) (d : Nat) (pins : List Nat) : Option Clock := do
  let [h,s,b0,b2,stall,miss,av,ab,ae,ap,bv,bb,be,bp,cv,cb,ce,cp,
       tail,f,fi,p0,p1,p2,p3,p4,p5,p6,l0,l1,l2] := pins | none
  guard (h < 32 && s < 4 && [b0,b2,stall,miss].all (· < 2) &&
    [av,ab,ae,ap,bv,bb,be,bp,cv,cb,ce,cp].all (· < 2^32) &&
    tail < 32 && d < 8 && f < 8 && fi < 8 && [p0,p1,p2,p3,p4,p5,p6,l0,l1,l2].all (· < 256))
  let r : Rob := ⟨BitVec.ofNat 5 h,BitVec.ofNat 2 s,BitVec.ofNat 1 b0,BitVec.ofNat 1 b2,
    BitVec.ofNat 1 stall,BitVec.ofNat 1 miss,bank av ab ae ap,bank bv bb be bp,bank cv cb ce cp⟩
  guard (check r)
  let one := fun (k n : Nat) => BitVec.ofNat 1 (k / 2^n)
  let u := fun n => Pins.mk r.state (BitVec.ofNat 5 tail) (one d n) (one f n) (one fi n)
    (port p0) (port p1) (port p2) (port p3) (port p4) (port p5) (port p6) (port l0) (port l1) (port l2)
  return {mask := (maskOf r).toNat, head := some h, check := fun t =>
    compareBank .first (u 0) r.a.busy t.a.busy && compareBank .second (u 1) r.b.busy t.b.busy &&
    compareBank .third (u 2) r.c.busy t.c.busy}

def rocketClock (w : Nat) (pins : List Nat) : Option Clock := do
  let [valid,xcpt,replay,mem,rocc,wx,csr,inst,data,nack,faults,
       resp,hasData,retry,tag,response,csrData,late,dst,lateData] := pins | none
  guard ([valid,xcpt,replay,mem,rocc,wx,nack,resp,hasData,retry,late].all (· < 2) &&
    csr < 8 && inst < 2^32 && faults < 64 && tag < 128 && dst < 32 &&
    [data,response,csrData,lateData].all (· < 2^64))
  let b := BitVec.ofNat 1
  let v := BitVec.ofNat 64
  let side : Side := ⟨b valid,b xcpt,b replay,b rocc,b nack,BitVec.ofNat 6 faults,
    b resp,b hasData,b retry,BitVec.ofNat 7 tag,v response,v csrData,b late,BitVec.ofNat 5 dst,v lateData⟩
  let ctrl := BitVec.ofNat 12 (csr*512 + mem*32 + wx*4)
  let (commit,trap,en,addr,value) := RetireHW.rocket side (BitVec.ofNat 32 inst) ctrl (v data)
  guard (trap == 0 && en.toNat == w)
  return {mask := commit.toNat, port := if en == 1 then some (addr.toNat,value.toNat) else none}

end SailBridge.ClockReplay
