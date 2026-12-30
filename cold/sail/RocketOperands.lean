import RetireTrace
import RocketOperandViews

/-! ID operands on the ordinary uncompressed integer path. We model the
    register-file RAM as 31 cells and an arbitrary value at index 31.
    Its Moore graph is compared with RocketOperandRF.sv in the same run.
    Zero-register reads bypass this value, even if a producer names x0. -/
noncomputable section
namespace SailBridge.Retirement
open IntegerHW Sequence RetireHW
namespace RocketOperands
open RocketOperandViews
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev File := BitVec 5 → Data
structure Pending where
  old : ExStage
  lBy : Bit
  lLo : BitVec 2
  lHi : BitVec 62
  rBy : Bit
  rLo : BitVec 2
  rHi : BitVec 62
  exValid : Bit
  exWrite : Bit
  exInst : Word
  memValid : Bit
  memWrite : Bit
  memInst : Word
  memLoad : Bit
  wbWrite : Bit
  wbDst : BitVec 5
  wbData : Data

def empty : Pending :=
  ⟨(0,0,0,0,0,0,0,0,0),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

-- The producers are named at ID. Values in e are forwarded at EX one
-- edge later. The youngest matching producer wins, including when all
-- three name the same destination.
def latestWord (q : Pending) (e : RocketExtra) (r : BitVec 5) (data : Data) :=
  if r = 0 then 0 else
  if q.exValid = 1 ∧ q.exWrite = 1 ∧ d q.exInst = r then e.mem else
  if q.memValid = 1 ∧ q.memWrite = 1 ∧ d q.memInst = r then
    if q.memLoad = 1 then e.cache else e.wb
  else if q.wbWrite = 1 ∧ q.wbDst = r then q.wbData else data

def visible (q : Pending) (e : RocketExtra) (f : File) (r : BitVec 5) :=
  latestWord q e r (f (~~~r))

theorem empty_visible (e : RocketExtra) (f : File) (r : BitVec 5) :
    visible empty e f r = if r = 0 then 0 else f (~~~r) := by
  simp [visible,latestWord,empty]

def latch (q : Pending) (w : Word) (l r : BitVec 5) (x y : Data) (kill : Bit) :=
  capture w 0 0 0 0 0 0x0014112d l 0 0 0 0 0 0 0 0 0 0 0 0 0 r w kill
    q.wbWrite q.wbDst q.wbData q.exValid q.exWrite q.exInst q.memValid
    q.memWrite q.memInst q.memLoad x y q.lBy q.lLo q.lHi q.rBy q.rLo q.rHi

theorem addresses (q : Pending) (w : Word) (l r : BitVec 5) (x y : Data) (kill : Bit) :
    (latch q w l r x y kill).2.2.2.2.2.2 =
      (~~~l,1,~~~r,1,~~~q.wbDst,BitVec.ofBool (q.wbWrite == 1 && q.wbDst != 0),q.wbData) := by
  simp only [latch,capture,Prod.mk.injEq,Bit,Data]
  bv_decide

theorem hold (q : Pending) (w : Word) (l r : BitVec 5) (x y : Data) :
    let (a,b,c,d,e,f,_) := latch q w l r x y 1
    (a,b,c,d,e,f) = (q.lBy,q.lLo,q.lHi,q.rBy,q.rLo,q.rHi) := by
  simp only [latch,capture,Prod.mk.injEq,Bit]
  bv_decide

theorem ibuf (w : Word) (pc : BitVec 40) (old : Word)
    (aligned : pc.extractLsb' 0 2 = 0) (full : w.extractLsb' 0 2 = 3) :
    expand w pc 0 old = (w,a w,b w,0,w) := by
  simp only [expand,a,b,Prod.mk.injEq,Word] at *
  bv_decide

theorem sources (q : Pending) (e : RocketExtra) (w : Word) (x y : Data)
    (legal : valid w ∨ validI w ∨ validW w) :
    let (u,l,h,v,r,k,_) := latch q w (a w) (b w) x y 0
    bypass u l h e.mem e.wb e.cache = latestWord q e (a w) x ∧
    ((op7 w = 0x33 ∨ op7 w = 0x3b) →
      bypass v r k e.mem e.wb e.cache = latestWord q e (b w) y) := by
  simp only [valid,validI,validW,minor,op7,top7] at legal
  dsimp only [latch,capture,bypass,latestWord,op7,a,b,d]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

open Registers
def drive (e : RocketExtra) (s : ExStage) (u : Bit) (l : BitVec 2) (h : BitVec 62)
    (v : Bit) (r : BitVec 2) (k : BitVec 62) :=
  let (dw,fn,s1,s2,sel,inst,rvc,live,exc) := s
  if live = 1 ∧ exc = 0 then
    (IntegerViews.rocketX dw fn s1 s2 sel inst e.pc rvc u l h v r k
      e.mem e.wb e.cache).2.2.2.2
  else 0

theorem selected (e : RocketExtra) (old : ExStage) (w : Word)
    (legal : Mixed.legal w) (u : Bit) (l : BitVec 2) (h : BitVec 62)
    (v : Bit) (r : BitVec 2) (k : BitVec 62) (x y : Data)
    (aOK : bypass u l h e.mem e.wb e.cache = x)
    (bOK : (op7 w = 0x33 ∨ op7 w = 0x3b) → bypass v r k e.mem e.wb e.cache = y) :
    drive e (transfer w old 0) u l h v r k = rocketPipe e w x y := by
  let ex := {e with rvc := 0, sel := 0}
  unfold rocketPipe
  rcases legal with reg|⟨im,_⟩|word
  · rw [transferR _ reg old, exR _ reg]
    change (rocket ex w (code w) u l h v r k).2.2.2.2 =
      (rocket e w (code w) 0 (low x) (high x) 0 (low y) (high y)).2.2.2.2
    rw [rocket_ok ex _ reg,rocket_ok e _ reg]
    dsimp only [ex]
    rw [aOK,bOK (.inl reg.1),unforwarded,unforwarded]
  · rw [transferI _ im old, exI _ im]
    change (rocketI ex w u l h v r k).2.2.2.2 =
      (rocketI e w 0 (low x) (high x) 0 (low y) (high y)).2.2.2.2
    rw [rocketI_ok ex _ im,rocketI_ok e _ im]
    dsimp only [ex]
    rw [aOK,unforwarded]
  · rw [transferW _ word old,exW _ word]
    have standard : drive e (accepted w 0 (wcode w) (op7 w == 0x1b)) u l h v r k =
        (rocketW ex w u l h v r k).2.2.2.2 := by
      unfold drive accepted rocketW
      rcases word.1 with op | op <;> rw [op] <;> rfl
    rw [standard]
    change _ = (rocketW e w 0 (low x) (high x) 0 (low y) (high y)).2.2.2.2
    rw [rocketW_ok ex _ word,rocketW_ok e _ word]
    dsimp only [ex]
    rw [aOK,unforwarded,unforwarded]
    rcases word.1 with op|op
    · rw [bOK (.inr op)]
    · simp only [wrhs,op,if_true]

def executeHW (w : Word) (q : Pending) (e : RocketExtra) (f : File) :=
  let (u,l,h,v,r,k,_) :=
    latch q w (a w) (b w) (f (~~~a w)) (f (~~~b w)) 0
  drive e (transfer w q.old 0) u l h v r k

theorem execute_ok (m : Machine) (w : Word) (legal : Mixed.legal w)
    (e : RocketExtra) (q : Pending) (f : File)
    (regs : ∀ r, visible q e f r = m.reg r) :
    executeHW w q e f = Mixed.alu (.rocketUnit e) w m := by
  have ok : valid w ∨ validI w ∨ validW w := by
    rcases legal with h | ⟨h,_⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have pins := sources q e w (f (~~~a w)) (f (~~~b w)) ok
  unfold executeHW
  generalize latch q w (a w) (b w) (f (~~~a w)) (f (~~~b w)) 0 = t at pins ⊢
  obtain ⟨u,l,h,v,r,k,_⟩ := t
  exact selected e q.old w legal u l h v r k _ _ (pins.1.trans (regs _))
    (fun two => (pins.2 two).trans (regs _))

def decodeEvent (u : Advance) (p : Side) (e : RocketExtra) (w : Word)
    (q : Pending) (f : File) (n : Nat) : Option RVFI.Event :=
  let (i,pc,retire,_,we,addr,v) :=
    RetireHW.result u p w e.pc (retireCtrl w 0) (executeHW w q e f)
  if retire = 1 then some (event n (pc.signExtend 64) i (if we = 1 then ~~~addr else 0) v)
  else none

end RocketOperands

open RocketOperands

theorem Attempt.fromOperands (m : Machine) (n : Nat) (w : Word) (legal : Mixed.legal w)
    (e : RocketExtra) (u : Advance) (p : Side) (q : Pending) (f : File)
    (regs : ∀ r, visible q e f r = m.reg r)
    (path : clearPath u) (free : ¬collision p) (pc : e.pc.signExtend 64 = m.pc) :
    Attempt m n w (decodeEvent u p e w q f n) := by
  unfold decodeEvent
  rw [execute_ok m w legal e q f regs]
  exact Attempt.rocket e u p path free pc

end SailBridge.Retirement

namespace SailBridge.Retirement.RocketOperands
open IntegerHW Sequence RetireHW

def read (f : File) (r : BitVec 5) : Data := if r = 0 then 0 else f (~~~r)

-- Storage update uses the physical pins, before the address has been
-- complemented back to produce an architectural observation.
def store (f : File) (we : Bit) (addr : BitVec 5) (data : Data) (i : BitVec 5) :=
  if we = 1 ∧ addr = i then data else f i

theorem read_store (f : File) (we : Bit) (addr : BitVec 5) (data : Data) (r : BitVec 5) :
    read (store f we addr data) r =
      if r ≠ 0 ∧ we = 1 ∧ (~~~addr) = r then data else read f r := by
  dsimp only [read,store]
  bv_decide

theorem written (f : File) (dst : BitVec 5) (data : Data) (r : BitVec 5) :
    read (store f (BitVec.ofBool (dst != 0)) (~~~dst) data) r =
      if r ≠ 0 ∧ dst = r then data else read f r := by
  rw [read_store]
  bv_decide

theorem unused (f : File) (dst : BitVec 5) (data : Data) :
    store f (BitVec.ofBool (dst != 0)) (~~~dst) data 31 = f 31 := by
  dsimp only [store]
  bv_decide

end SailBridge.Retirement.RocketOperands

namespace SailBridge.Retirement
open IntegerHW Sequence RetireHW
namespace RocketOperands
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

-- The first evaluation determines both RF read addresses independently
-- of the data inputs (addresses). The second closes the feedback. Index
-- 31 can hold any value and is masked by zero-register selection.
def issue (q : Pending) (e : RocketExtra) (f : File) (w : Word) (buf : Word) :=
  let (inst,left,right,_,_) := RocketOperandViews.expand w e.pc 0 buf
  let (l,_,r,_,_) := (latch q inst left right 0 0 0).2.2.2.2.2.2
  let (u,x,h,v,y,k,_) := latch q inst left right (f l) (f r) 0
  drive e (transfer inst q.old 0) u x h v y k

theorem issue_ok (m : Machine) (w : Word) (legal : Mixed.legal w)
    (e : RocketExtra) (q : Pending) (f : File) (buf : Word)
    (aligned : e.pc.extractLsb' 0 2 = 0) (regs : ∀ r, visible q e f r = m.reg r) :
    issue q e f w buf = Mixed.alu (.rocketUnit e) w m := by
  have width : w.extractLsb' 0 2 = 3 := by
    unfold Mixed.legal at legal
    rcases legal with h | ⟨h,_⟩ | h
    · have op := h.1
      bv_decide
    · have op := h.1
      bv_decide
    · have op := h.1
      unfold op7 at op
      bv_decide
  unfold issue
  rw [ibuf _ _ _ aligned width]
  dsimp only
  have addrs := addresses q w (a w) (b w) 0 0 0
  generalize latch q w (a w) (b w) 0 0 0 = t at addrs ⊢
  obtain ⟨_,_,_,_,_,_,pins⟩ := t
  change pins = _ at addrs
  subst pins
  exact execute_ok m w legal e q f regs

def pins (u : Advance) (p : Side) (e : RocketExtra) (w buf : Word)
    (q : Pending) (f : File) :=
  RetireHW.result u p w e.pc (retireCtrl w 0) (issue q e f w buf)

def physicalEvent (u : Advance) (p : Side) (e : RocketExtra) (w buf : Word)
    (q : Pending) (f : File) (n : Nat) : Option RVFI.Event :=
  let (i,pc,retire,_,we,addr,v) := pins u p e w buf q f
  if retire = 1 then some (event n (pc.signExtend 64) i (if we = 1 then ~~~addr else 0) v)
  else none

def nextFile (u : Advance) (p : Side) (e : RocketExtra) (w buf : Word)
    (q : Pending) (f : File) : File :=
  let (_,_,_,_,we,addr,v) := pins u p e w buf q f
  store f we addr v

-- The same three pins which produce the event update the next file.
-- This concerns this physical write only. A separate incoming file
-- invariant accounts for older operations pending during ID.
theorem wb_effect (u : Advance) (p : Side) (e : RocketExtra) (w buf : Word)
    (q : Pending) (f : File) (n : Nat) (ev : RVFI.Event)
    (fired : physicalEvent u p e w buf q f n = some ev) (r : BitVec 5) :
    read (nextFile u p e w buf q f) r =
      if r ≠ 0 ∧ ev.rd = r then ev.value else read f r := by
  unfold physicalEvent at fired
  unfold nextFile
  generalize pins u p e w buf q f = t at fired ⊢
  obtain ⟨i,pc,retire,trap,we,addr,v⟩ := t
  dsimp only at fired ⊢
  split at fired
  · cases fired
    rw [read_store]
    dsimp only [event]
    bv_decide
  contradiction

end RocketOperands
open RocketOperands

theorem Attempt.fromFile (m : Machine) (n : Nat) (w buf : Word) (legal : Mixed.legal w)
    (e : RocketExtra) (u : Advance) (p : Side) (q : Pending) (f : File)
    (regs : ∀ r, visible q e f r = m.reg r)
    (path : clearPath u) (free : ¬collision p) (pc : e.pc.signExtend 64 = m.pc)
    (aligned : e.pc.extractLsb' 0 2 = 0) :
    Attempt m n w (physicalEvent u p e w buf q f n) := by
  unfold physicalEvent pins
  rw [issue_ok m w legal e q f buf aligned regs]
  exact Attempt.rocket e u p path free pc

end SailBridge.Retirement
