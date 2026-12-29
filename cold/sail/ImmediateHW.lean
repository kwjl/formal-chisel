import IntegerHW

/-! Both short and register-file immediate encodings on BOOM, and the
    immediate expansion and bypass mux on Rocket. -/
namespace IntegerHW
open IntegerViews
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def validI (w : Word) : Prop :=
  w.extractLsb' 0 7 = 0x13 ∧
  (minor w = 1 → w.extractLsb' 26 6 = 0) ∧
  (minor w = 5 → w.extractLsb' 26 6 = 0 ∨ w.extractLsb' 26 6 = 16)

def icode (w : Word) : Fn :=
  if minor w = 5 ∧ w.getLsbD 30 then 11 else
  if minor w = 2 then 12 else if minor w = 3 then 14 else (minor w).zeroExtend 5

def imm (w : Word) := (w.extractLsb' 20 12).signExtend 64

def icontrol (w : Word) :=
  let (dw,fn,left,right,r1,_,rd,mov,sel,ip,small) := boomD w 0 0
  (dw,fn,left,right,r1,rd,mov,boomImmediate sel small (ip.zeroExtend 64))

theorem decodeI_ok (w : Word) (h : validI w) :
    icontrol w = (1, icode w, 0, 1, 0#1 ++ a w, 0#1 ++ d w, 0, imm w) ∧
    rocketD w = 5 := by
  simp only [validI, minor] at h
  simp only [icontrol, boomD, rocketD, boomImmediate, icode, imm, minor, a, d]
  simp only [Prod.mk.injEq, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def boomI (ex : BoomExtra) (w : Word) (x y : Data) :=
  let (dw,fn,left,right,_,_,mov,v) := icontrol w
  let (_,_,_,_,out) := boomX left right dw fn x y v mov 0 0 ex.br ex.pred
    ex.alias ex.pc ex.lob ex.edge ex.pimm ex.prs1
  out

theorem boomI_ok (ex : BoomExtra) (w : Word) (h : validI w) (x y : Data) :
    boomI ex w x y = result (icode w) x (imm w) := by
  rw [boomI, (decodeI_ok w h).1]
  simp only [validI, minor] at h
  simp only [boomX, result, icode, minor, imm]
  simp only [Data, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def rocketI (ex : RocketExtra) (w : Word)
    (u : BitVec 1) (l : BitVec 2) (h : BitVec 62)
    (v : BitVec 1) (r : BitVec 2) (k : BitVec 62) :=
  rocketX 1 (icode w) 1 3 4 w ex.pc ex.rvc u l h v r k ex.mem ex.wb ex.cache

theorem rocketI_ok (ex : RocketExtra) (w : Word) (h : validI w)
    (u : BitVec 1) (l : BitVec 2) (hi : BitVec 62)
    (v : BitVec 1) (r : BitVec 2) (k : BitVec 62) :
    let x := bypass u l hi ex.mem ex.wb ex.cache
    rocketI ex w u l hi v r k = (1,icode w,imm w,x,result (icode w) x (imm w)) := by
  simp only [validI, minor] at h
  simp only [rocketI, rocketX, result, bypass, icode, minor, imm]
  simp only [Prod.mk.injEq, Data, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end IntegerHW
