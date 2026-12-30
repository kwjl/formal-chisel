import MemHWViews
import Sequence

/-! LD and SD datapaths in the linked BOOM and Rocket tiles. The
architectural operands and selected memory word are explicit inputs. -/
noncomputable section
namespace SailBridge.MemHW
open Sequence MemHWViews
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Data := BitVec 64
abbrev Word := BitVec 32
abbrev Cmd := BitVec 5
abbrev Size := BitVec 2

def baseVal (m : Machine) (w : Word) := m.reg (w.extractLsb' 15 5)
def srcVal (m : Machine) (w : Word) := m.reg (w.extractLsb' 20 5)
def ldOff (w : Word) := (w.extractLsb' 20 12).signExtend 64
def sdOff (w : Word) := (w.extractLsb' 25 7 ++ w.extractLsb' 7 5).signExtend 64
def loadAddr (m : Machine) (w : Word) := baseVal m w + ldOff w
def storeAddr (m : Machine) (w : Word) := baseVal m w + sdOff w

-- Immediate register response contains the packed bits selected in ID.
def boomCtrl (w : Word) :=
  let (cmd,sz,sg,sel,imm,p) := boomDecode w 0 0
  (cmd,sz,sg,boomImm sel p (imm.zeroExtend 64))

theorem boomLD (w : Word) (enc : w &&& 0x707f = 0x3003) :
    boomCtrl w = (0,3,1,ldOff w) := by
  simp only [boomCtrl,boomDecode,boomImm,ldOff,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem boomSD (w : Word) (enc : w &&& 0x707f = 0x3023) :
    boomCtrl w = (1,3,1,sdOff w) := by
  simp only [boomCtrl,boomDecode,boomImm,sdOff,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Full width instruction in ID, no kill, interrupt, fault or replay.
def rocketCtrl (w : Word) :=
  rocketDecode w 0 0 0 0 0 0x0014112d (w.extractLsb' 15 5) 0 0 0 0 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (w.extractLsb' 20 5)

theorem rocketLD (w : Word) (enc : w &&& 0x707f = 0x3003) :
    rocketCtrl w = (1,0,1,3,4,w,0,1,0,1,0,3,0) := by
  simp only [rocketCtrl,rocketDecode,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem rocketSD (w : Word) (enc : w &&& 0x707f = 0x3023) :
    rocketCtrl w = (1,0,1,3,0,w,0,1,0,1,1,3,1) := by
  simp only [rocketCtrl,rocketDecode,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

abbrev Req := Data × Cmd × Size × BitVec 1 × Data

-- Integers in the ordinary register input path. The memory EX address
-- and store payload are separate outputs. BOOM dispatches separate uops.
def req (boom : Bool) (w : Word) (x y : Data) : Req :=
  if boom then
    let (cmd,sz,sg,imm) := boomCtrl w
    (boomAddr x imm,cmd,sz,sg,(boomData y 0 1 1).1)
  else
    let (dw,fn,l,r,sel,word,compressed,v,_,mem,cmd,sz,rx) := rocketCtrl w
    let addr := rocketAddr dw fn l r sel word 0 compressed
      0 (x.extractLsb' 0 2) (x.extractLsb' 2 62)
      0 (y.extractLsb' 0 2) (y.extractLsb' 2 62) 0 0 0
    let reg := rocketCapture 0 (y.extractLsb' 0 2) (y.extractLsb' 2 62)
      0 0 0 sz v 0 0 rx mem cmd 0 0 0
    let (c,s,sg) := rocketReq cmd sz word
    (addr.zeroExtend 64,c,s,sg,rocketData 0 0 reg)

theorem addrLoad (boom : Bool) (w : Word) (x y : Data) (enc : w &&& 0x707f = 0x3003)
    (low : x < 0x4000000000) (fits : x + ldOff w < 0x4000000000) :
    let (a,cmd,sz,sg,_) := req boom w x y
    (a,cmd,sz,sg) = (x + ldOff w,0,3,1) := by
  cases boom
  · simp only [req, Bool.false_eq_true, if_false, rocketLD w enc,rocketAddr,rocketReq,Prod.mk.injEq,ldOff] at *
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  · simp only [req, if_true, boomLD w enc,boomAddr,Prod.mk.injEq]
    bv_decide -structures -enums

theorem addrStore (boom : Bool) (w : Word) (x y : Data) (enc : w &&& 0x707f = 0x3023)
    (low : x < 0x4000000000) (fits : x + sdOff w < 0x4000000000) :
    req boom w x y = (x + sdOff w,1,3,1,y) := by
  cases boom
  · simp only [req, Bool.false_eq_true, if_false, rocketSD w enc,rocketAddr,rocketReq,rocketCapture,rocketData,
      Prod.mk.injEq,sdOff] at *
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  · simp only [req, if_true, boomSD w enc,boomAddr,boomData,Prod.mk.injEq]
    bv_decide -structures -enums

-- Request accepted in Rocket stage one. Old data and mask are
-- unconstrained, and the result of the store ALU is sampled in stage two.
def rocketWrite (a : Data) (cmd : Cmd) (sz : Size) (d : Data)
    (m : BitVec 8) (old : Data) (lo hi : Data) :=
  let (c,addr,mask,data) := rocketS1 (a.extractLsb' 0 40) cmd sz d m 1 0 0 0 m old
  (addr,mask,rocketS2 c mask data lo hi)

theorem rocketWrite_ok (a d : Data) (m : BitVec 8) (old lo hi : Data)
    (align : a.extractLsb' 0 3 = 0) :
    rocketWrite a 1 3 d m old lo hi = (a.extractLsb' 0 40,255,d) := by
  simp only [rocketWrite,rocketS1,rocketS2,Prod.mk.injEq]
  bv_decide -structures -enums

-- Store travels through the BOOM S2/S3 latches. The AMO unit
-- emits two copies of the doubleword and exactly one bank enable.
def boomWrite (a : Data) (cmd : Cmd) (sz : Size) (d : Data) (old : BitVec 128) :=
  let (addr,c,s,word) := boomS2 (a.extractLsb' 0 40) cmd sz d
  boomS3 addr c s word old

theorem boomWrite_ok (a d : Data) (old : BitVec 128) (align : a.extractLsb' 0 3 = 0) :
    boomWrite a 1 3 d old =
      (255,a.extractLsb' 0 12,if a.getLsbD 3 then 2 else 1,d ++ d) := by
  simp only [boomWrite,boomS2,boomS3,Prod.mk.injEq]
  bv_decide -structures -enums

theorem rocketRead_ok (a d : Data) (count : BitVec 7) (reservation : BitVec 34)
    (align : a.extractLsb' 0 3 = 0) :
    let (lo,hi) := if a.getLsbD 3 then (0,d) else (d,0)
    rocketRead (a.extractLsb' 0 40) 0 3 1 lo hi count reservation = (d,d) := by
  cases h : a.getLsbD 3 <;> simp only [Bool.false_eq_true,if_false,if_true,rocketRead,Prod.mk.injEq] <;> bv_decide -structures -enums

theorem boomRead_ok (a d high : Data) (ty : BitVec 3) (sc reserve : BitVec 1)
    (align : a.extractLsb' 0 3 = 0) :
    boomRead (a.extractLsb' 0 40) 0 3 1 (high ++ d) ty sc reserve = d := by
  simp only [boomRead]
  bv_decide -structures -enums

def ldPins (boom : Bool) (m : Machine) (w : Word) :=
  let (a,c,s,sg,_) := req boom w (baseVal m w) (srcVal m w)
  (a,c,s,sg)

def loadEventFrom (boom : Bool) (m : Machine) (n : Nat) (w : Word) (data : Data) : RVFI.Event :=
  let (addr,cmd,sz,sg) := ldPins boom m w
  let rd := w.extractLsb' 7 5
  let value := if boom then
      boomRead (addr.extractLsb' 0 40) cmd sz sg (0#64 ++ data) 0 0 0
    else
      let (lo,hi) := if addr.getLsbD 3 then (0,data) else (data,0)
      (rocketRead (addr.extractLsb' 0 40) cmd sz sg lo hi 0 0).1
  ⟨n,m.pc,w,rd,visible rd value,addr,RVFI.bytes sz,0,value,0⟩

def loadEvent (boom : Bool) (m : Machine) (n : Nat) (w : Word) :=
  loadEventFrom boom m n w (m.mem (index (loadAddr m w)))

def storeEvent (boom : Bool) (m : Machine) (n : Nat) (w : Word) : RVFI.Event :=
  let (addr,cmd,sz,_,d) := req boom w (baseVal m w) (srcVal m w)
  let (mask,data) := if boom then
      let (mask,_,bank,doubled) := boomWrite addr cmd sz d 0
      (mask,if bank = 2 then doubled.extractLsb' 64 64 else doubled.extractLsb' 0 64)
    else
      let (_,mask,data) := rocketWrite addr cmd sz d 0 0 0 0
      (mask,data)
  ⟨n,m.pc,w,0,0,addr,0,mask,0,data⟩

theorem loadForm (boom : Bool) (m : Machine) (n : Nat) (w : Word) (data : Data)
    (enc : w &&& 0x707f = 0x3003) (low : baseVal m w < 0x4000000000)
    (fits : loadAddr m w < 0x4000000000) (align : (loadAddr m w).extractLsb' 0 3 = 0) :
    loadEventFrom boom m n w data =
      ⟨n,m.pc,w,w.extractLsb' 7 5,visible (w.extractLsb' 7 5) data,loadAddr m w,255,0,data,0⟩ := by
  have equ : ldPins boom m w = (loadAddr m w,0,3,1) :=
    addrLoad boom w (baseVal m w) (srcVal m w) enc low fits
  unfold loadEventFrom
  rw [equ]
  cases boom
  · simp only [Bool.false_eq_true,if_false,rocketRead_ok _ data 0 0 align]
    rfl
  · simp only [if_true,boomRead_ok _ data 0#64 0 0 0 align]
    rfl

theorem storeForm (boom : Bool) (m : Machine) (n : Nat) (w : Word)
    (enc : w &&& 0x707f = 0x3023) (low : baseVal m w < 0x4000000000)
    (fits : storeAddr m w < 0x4000000000) (align : (storeAddr m w).extractLsb' 0 3 = 0) :
    storeEvent boom m n w = ⟨n,m.pc,w,0,0,storeAddr m w,0,255,0,m.reg (w.extractLsb' 20 5)⟩ := by
  have equ : req boom w (baseVal m w) (srcVal m w) = (storeAddr m w,1,3,1,srcVal m w) :=
    addrStore boom w _ _ enc low fits
  unfold storeEvent
  rw [equ]
  cases boom
  · simp only [Bool.false_eq_true,if_false,rocketWrite_ok _ _ 0 0 0 0 align]
    rfl
  · simp only [if_true,boomWrite_ok _ _ 0 align]
    have lo : (srcVal m w ++ srcVal m w).extractLsb' 0 64 = srcVal m w := by bv_decide -structures -enums
    have hi : (srcVal m w ++ srcVal m w).extractLsb' 64 64 = srcVal m w := by bv_decide -structures -enums
    simp only [lo,hi,ite_self]
    rfl

theorem memoryDecode (w : Word) (enc : w &&& 0x707f = 0x3003 ∨ w &&& 0x707f = 0x3023) :
    decode w = if w &&& 0x707f = 0x3003 then .ld else .st := by
  have masks :
      w &&& 0xfe00707f ≠ 0x33 ∧ w &&& 0xfe00707f ≠ 0x40000033 ∧
      w &&& 0xfe00707f ≠ 0x4033 ∧ w &&& 0xfe00707f ≠ 0x6033 ∧
      w &&& 0xfe00707f ≠ 0x7033 ∧ w &&& 0x707f ≠ 0x13 ∧
      w &&& 0xfc00707f ≠ 0x1013 ∧ w &&& 0x7f ≠ 0x17 ∧
      w &&& 0x707f ≠ 0x1063 ∧ w &&& 0x7fff ≠ 0x67 ∧ w ≠ 0x6f ∧
      ((w &&& 0x7f = 0x03 ∧ w &&& 0x707f ≠ 0x7003) ↔ w &&& 0x707f = 0x3003) ∧
      (w &&& 0x707f ≠ 0x3003 → w &&& 0x407f = 0x23) := by bv_decide -structures -enums
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,r⟩ := masks
  simp only [decode,if_neg a,if_neg b,if_neg c,if_neg d,if_neg e,if_neg f,if_neg g,
    if_neg h,if_neg i,if_neg j,if_neg k,l]
  by_cases ld : w &&& 0x707f = 0x3003
  · rw [if_pos ld,if_pos ld]
  · rw [if_neg ld,if_neg ld,if_pos (r ld)]

theorem decodeLoad (w : Word) (enc : w &&& 0x707f = 0x3003) : decode w = .ld := by
  rw [memoryDecode w (.inl enc), if_pos enc]

theorem decodeStore (w : Word) (enc : w &&& 0x707f = 0x3023) : decode w = .st := by
  rw [memoryDecode w (.inr enc), enc, if_neg (by decide)]

theorem load (boom : Bool) (m : Machine) (n : Nat) (w : Word)
    (enc : w &&& 0x707f = 0x3003) (low : baseVal m w < 0x4000000000)
    (fits : loadAddr m w < 0x4000000000) (align : (loadAddr m w).extractLsb' 0 3 = 0) :
    matchesEffect m (loadEvent boom m n w) (effect m (loadEvent boom m n w)) = true := by
  unfold loadEvent
  rw [loadForm boom m n w _ enc low fits align]
  have sz : w.extractLsb' 12 2 = 3 := by bv_decide -structures -enums
  simp only [effect,decodeLoad w enc,predict,x,immediate,RVFI.Event.size,sz]
  change matchesEffect m _ (.load (loadAddr m w) (RVFI.extend
    (m.mem (index (loadAddr m w)) >>> lane (loadAddr m w)) 3 true)) = true
  simp only [matchesEffect,RVFI.Event.size,sz,lane,align,aligned,RVFI.extend,RVFI.bytes]
  simp

theorem store (boom : Bool) (m : Machine) (n : Nat) (w : Word)
    (enc : w &&& 0x707f = 0x3023) (low : baseVal m w < 0x4000000000)
    (fits : storeAddr m w < 0x4000000000) (align : (storeAddr m w).extractLsb' 0 3 = 0) :
    matchesEffect m (storeEvent boom m n w) (effect m (storeEvent boom m n w)) = true := by
  rw [storeForm boom m n w enc low fits align]
  have sz : w.extractLsb' 12 2 = 3 := by bv_decide -structures -enums
  simp only [effect,decodeStore w enc,predict,x,y,storeImm]
  change matchesEffect m _ (.store (storeAddr m w) (m.reg (w.extractLsb' 20 5))) = true
  simp only [matchesEffect,RVFI.Event.size,sz,align,aligned,RVFI.extend,RVFI.bytes]
  simp

-- SD x2,0(x1), with x1 = 8 and x2 = 16. Deliberately crossing the
-- adder source changes the translated DCache request from 8 to 16.
theorem crossedBase :
    rocketAddr 1 0 1 3 0 0x0020b023 0 0 0 0 2 0 0 4 0 0 0 = 8 ∧
    rocketAddrFault 1 0 1 3 0 0x0020b023 0 0 0 0 2 0 0 4 0 0 0 = 16 := by
  decide

end SailBridge.MemHW
