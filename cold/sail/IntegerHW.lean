import IntegerViews

/-! Word-to-control and operand-to-result lemmas over the translated
    instruction decode and integer execution paths in the mixed product. -/
namespace IntegerHW
open IntegerViews
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

abbrev Word := BitVec 32
abbrev Data := BitVec 64
abbrev Fn := BitVec 5

def a (w : Word) := w.extractLsb' 15 5
def b (w : Word) := w.extractLsb' 20 5
def d (w : Word) := w.extractLsb' 7 5
def minor (w : Word) := w.extractLsb' 12 3

-- RV64I register-register ALU (all ten encodings).
def valid (w : Word) : Prop :=
  w.extractLsb' 0 7 = 0x33 ∧ (w.extractLsb' 25 7 = 0 ∨
    (w.extractLsb' 25 7 = 0x20 ∧ (minor w = 0 ∨ minor w = 5)))

def code (w : Word) : Fn :=
  if w.getLsbD 30 then (if minor w = 0 then 10 else 11)
  else if minor w = 2 then 12 else if minor w = 3 then 14 else (minor w).zeroExtend 5

def control (w : Word) :=
  let (dw,fn,left,right,r1,r2,rd,mov,_,_,_) := boomD w 0 0
  (dw,fn,left,right,r1,r2,rd,mov)

theorem decode_ok (w : Word) (h : valid w) :
    control w = (1, code w, 0, 0, 0#1 ++ a w, 0#1 ++ b w, 0#1 ++ d w,
      BitVec.ofBool (code w == 0 && a w == 0)) ∧ rocketD w = 7 := by
  simp only [valid, minor] at h
  simp only [control, boomD, rocketD, code, minor, a, b, d]
  simp only [Prod.mk.injEq, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

structure BoomExtra where
  imm : Data
  br : BitVec 4
  pred : BitVec 1
  alias : BitVec 1
  pc : BitVec 40
  lob : BitVec 6
  edge : BitVec 1
  pimm : BitVec 5
  prs1 : BitVec 7

def boom (extra : BoomExtra) (w : Word) (x y : Data) :=
  let (dw,fn,left,right,_,_,_,mov) := control w
  let (_,_,_,_,v) := boomX left right dw fn x y extra.imm mov 0 0 extra.br extra.pred
    extra.alias extra.pc extra.lob extra.edge extra.pimm extra.prs1
  v

def bypass (on : BitVec 1) (lo : BitVec 2) (hi : BitVec 62) (mem wb cache : Data) :=
  if on = 0 then hi ++ lo else
  if lo = 0 then 0 else if lo = 1 then mem else if lo = 2 then wb else cache

structure RocketExtra where
  sel : BitVec 3
  pc : BitVec 40
  rvc : BitVec 1
  mem : Data
  wb : Data
  cache : Data

def rocket (ex : RocketExtra) (w : Word) (fn : Fn)
    (u : BitVec 1) (l : BitVec 2) (h : BitVec 62)
    (v : BitVec 1) (r : BitVec 2) (k : BitVec 62) :=
  rocketX 1 fn 1 2 ex.sel w ex.pc ex.rvc u l h v r k ex.mem ex.wb ex.cache

def result (fn : Fn) (x y : Data) : Data :=
  if fn = 0 then x + y else if fn = 10 then x - y else if fn = 4 then x ^^^ y
  else if fn = 6 then x ||| y else if fn = 7 then x &&& y
  else if fn = 1 then x <<< (y.extractLsb' 0 6)
  else if fn = 5 then x >>> (y.extractLsb' 0 6)
  else if fn = 11 then x.sshiftRight (y.extractLsb' 0 6).toNat
  else if fn = 12 then (BitVec.ofBool (x.slt y)).zeroExtend 64
  else (BitVec.ofBool (x.ult y)).zeroExtend 64

theorem boom_ok (ex : BoomExtra) (w : Word) (x y : Data) (h : valid w)
    (x0 : a w = 0 → x = 0) : boom ex w x y = result (code w) x y := by
  rw [boom, (decode_ok w h).1]
  simp only [valid, minor] at h
  simp only [a] at x0
  simp only [boomX, result, code, minor, a]
  simp only [Data, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem rocket_ok (ex : RocketExtra) (w : Word) (h : valid w)
    (u : BitVec 1) (l : BitVec 2) (hi : BitVec 62)
    (v : BitVec 1) (r : BitVec 2) (k : BitVec 62) :
    let x := bypass u l hi ex.mem ex.wb ex.cache
    let y := bypass v r k ex.mem ex.wb ex.cache
    rocket ex w (code w) u l hi v r k = (1,code w,y,x,result (code w) x y) := by
  simp only [valid, minor] at h
  simp only [rocket, rocketX, result, bypass, code, minor]
  simp only [Prod.mk.injEq, Data, Fn] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end IntegerHW
