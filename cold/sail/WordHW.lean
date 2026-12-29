import ImmediateHW

/-! RV64I 32-bit word arithmetic and shifts. The same imported views
    serve both widths. Shifts use only five bits, even for register rs2. -/
namespace IntegerHW
open IntegerViews
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def op7 (w : Word) := w.extractLsb' 0 7
def top7 (w : Word) := w.extractLsb' 25 7

def validW (w : Word) : Prop :=
  (op7 w = 0x3b ∨ op7 w = 0x1b) ∧
  ((minor w = 0 ∧ (op7 w = 0x1b ∨ top7 w = 0 ∨ top7 w = 32)) ∨
   (minor w = 1 ∧ top7 w = 0) ∨ (minor w = 5 ∧ (top7 w = 0 ∨ top7 w = 32)))

def wcode (w : Word) : Fn := if op7 w = 0x1b then icode w else code w

def wcontrol (w : Word) :=
  let (dw,fn,left,right,r1,r2,rd,mov,sel,ip,small) := boomD w 0 0
  (dw,fn,left,right,r1,rd,mov,if op7 w = 0x1b then
    boomImmediate sel small (ip.zeroExtend 64) else r2.zeroExtend 64)

theorem decodeW_ok (w : Word) (h : validW w) :
    wcontrol w = (0,wcode w,0,if op7 w = 0x1b then 1 else 0,0#1 ++ a w,0#1 ++ d w,0,
      if op7 w = 0x1b then imm w else (b w).zeroExtend 64) ∧
    rocketD w = (if op7 w = 0x1b then 5 else 7) := by
  simp only [validW, minor, top7, op7] at h
  simp only [wcontrol, boomD, rocketD, boomImmediate, wcode, icode, code, op7, imm, minor, a, b, d]
  simp only [Prod.mk.injEq, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def wresult (fn : Fn) (x y : Data) : Data :=
  let l := x.extractLsb' 0 32
  let r := y.extractLsb' 0 32
  let n := r.extractLsb' 0 5
  let v := if fn = 0 then l + r else if fn = 10 then l - r
    else if fn = 1 then l <<< n else if fn = 5 then l >>> n else l.sshiftRight n.toNat
  v.signExtend 64

def wrhs (w : Word) (y : Data) : Data := if op7 w = 0x1b then imm w else y

def boomW (ex : BoomExtra) (w : Word) (x y : Data) :=
  let (dw,fn,left,right,_,_,mov,v) := wcontrol w
  let (_,_,_,_,out) := boomX left right dw fn x y v mov 0 0 ex.br ex.pred
    ex.alias ex.pc ex.lob ex.edge ex.pimm ex.prs1
  out

theorem boomW_ok (ex : BoomExtra) (w : Word) (h : validW w) (x y : Data) :
    boomW ex w x y = wresult (wcode w) x (wrhs w y) := by
  rw [boomW, (decodeW_ok w h).1]
  simp only [validW, minor, top7, op7] at h
  simp only [boomX, wresult, wcode, wrhs, op7, code, icode, minor, imm, b]
  simp only [Data, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def rocketW (ex : RocketExtra) (w : Word)
    (u : BitVec 1) (l : BitVec 2) (h : BitVec 62)
    (v : BitVec 1) (r : BitVec 2) (k : BitVec 62) :=
  rocketX 0 (wcode w) 1 (if op7 w = 0x1b then 3 else 2) 4 w ex.pc ex.rvc
    u l h v r k ex.mem ex.wb ex.cache

theorem rocketW_ok (ex : RocketExtra) (w : Word) (h : validW w)
    (u : BitVec 1) (l : BitVec 2) (hi : BitVec 62)
    (v : BitVec 1) (r : BitVec 2) (k : BitVec 62) :
    let x := bypass u l hi ex.mem ex.wb ex.cache
    let y := wrhs w (bypass v r k ex.mem ex.wb ex.cache)
    rocketW ex w u l hi v r k = (0,wcode w,y,x,wresult (wcode w) x y) := by
  simp only [validW, minor, top7, op7] at h
  simp only [rocketW, rocketX, wresult, bypass, wcode, wrhs, op7, code, icode, minor, imm]
  simp only [Prod.mk.injEq, Data, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end IntegerHW
