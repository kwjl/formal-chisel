import WordHW

/-! The control data and enables for the EX registers come directly
    from the clocked Rocket_Rocket process. Condition on ID acceptance
    and no external fault, leaving the previous EX contents arbitrary. -/
namespace IntegerHW
open IntegerViews
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

abbrev ExStage := BitVec 1 × Fn × BitVec 2 × BitVec 3 × BitVec 3 × Word ×
  BitVec 1 × BitVec 1 × BitVec 1

def transfer (w : Word) (old : ExStage) (kill : BitVec 1) : ExStage :=
  let (dw,fn,l,r,sel,inst,rvc,v,exc) := old
  rocketDX w 0 0 0 0 0 0x0014112d (a w) 0 0 0 0 0 0 0 0 0 0 0 0 0
    dw fn l r sel inst rvc v exc kill

def accepted (w : Word) (dw : BitVec 1) (fn : Fn) (immediate : Bool) : ExStage :=
  (dw,fn,1,if immediate then 3 else 2,if immediate then 4 else 0,w,0,1,0)

theorem transferR (w : Word) (h : valid w) (old : ExStage) :
    transfer w old 0 = accepted w 1 (code w) false := by
  obtain ⟨dw,fn,l,r,sel,inst,rvc,v,exc⟩ := old
  simp only [valid,minor] at h
  simp only [transfer,rocketDX,accepted,code,a,minor]
  simp only [Prod.mk.injEq,Fn,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem transferI (w : Word) (h : validI w) (old : ExStage) :
    transfer w old 0 = accepted w 1 (icode w) true := by
  obtain ⟨dw,fn,l,r,sel,inst,rvc,v,exc⟩ := old
  simp only [validI,minor] at h
  simp only [transfer,rocketDX,accepted,icode,a,minor]
  simp only [Prod.mk.injEq,Fn,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem transferW (w : Word) (h : validW w) (old : ExStage) :
    transfer w old 0 = accepted w 0 (wcode w) (op7 w == 0x1b) := by
  obtain ⟨dw,fn,l,r,sel,inst,rvc,v,exc⟩ := old
  simp only [validW,minor,op7,top7] at h
  simp only [transfer,rocketDX,accepted,wcode,code,icode,a,minor,op7]
  simp only [Prod.mk.injEq,Fn,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- With neither an interrupt nor a replay, killing ID must clear valid
-- and exception and leave the EX payload alone, including the old opcode.
theorem killed (w : Word) (old : ExStage) :
    transfer w old 1 =
    let (dw,fn,l,r,sel,inst,rvc,_,_) := old
    (dw,fn,l,r,sel,inst,rvc,0,0) := by
  obtain ⟨dw,fn,l,r,sel,inst,rvc,v,exc⟩ := old
  simp only [transfer,rocketDX,a]
  simp only [Prod.mk.injEq,Fn,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def exOutput (ex : RocketExtra) (stage : ExStage)
    (l : BitVec 2) (h : BitVec 62) (r : BitVec 2) (k : BitVec 62) : Data :=
  let (dw,fn,s1,s2,sel,inst,rvc,v,exc) := stage
  if v = 1 ∧ exc = 0 then
    (rocketX dw fn s1 s2 sel inst ex.pc rvc 0 l h 0 r k ex.mem ex.wb ex.cache).2.2.2.2
  else 0

-- On full-width register ops and all word ops the incoming instruction
-- is uncompressed. The register path ignores the immediate selector.
theorem ex_aux (dw : BitVec 1) (fn : Fn) (right : BitVec 3) (w : Word)
    (ex : RocketExtra) (l r : BitVec 2) (h k : BitVec 62) (i j : BitVec 3)
    (legal : right = 2 ∨ (right = 3 ∧ i = j)) :
    (rocketX dw fn 1 right i w ex.pc 0 0 l h 0 r k ex.mem ex.wb ex.cache).2.2.2.2 =
    (rocketX dw fn 1 right j w ex.pc ex.rvc 0 l h 0 r k ex.mem ex.wb ex.cache).2.2.2.2 := by
  rcases legal with rfl|⟨rfl,rfl⟩ <;> simp only [rocketX] <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem exR (w : Word) (h : valid w) (old : ExStage) (ex : RocketExtra)
    (l r : BitVec 2) (x y : BitVec 62) :
    exOutput ex (transfer w old 0) l x r y =
      (rocket ex w (code w) 0 l x 0 r y).2.2.2.2 := by
  rw [transferR w h]
  exact ex_aux 1 (code w) 2 w ex l r x y 0 ex.sel (.inl rfl)

theorem exI (w : Word) (h : validI w) (old : ExStage) (ex : RocketExtra)
    (l r : BitVec 2) (x y : BitVec 62) :
    exOutput ex (transfer w old 0) l x r y =
      (rocketI ex w 0 l x 0 r y).2.2.2.2 := by
  rw [transferI w h]
  exact ex_aux 1 (icode w) 3 w ex l r x y 4 4 (.inr ⟨rfl,rfl⟩)

theorem exW (w : Word) (h : validW w) (old : ExStage) (ex : RocketExtra)
    (l r : BitVec 2) (x y : BitVec 62) :
    exOutput ex (transfer w old 0) l x r y =
      (rocketW ex w 0 l x 0 r y).2.2.2.2 := by
  rw [transferW w h]
  unfold accepted rocketW
  rcases h.1 with op|op <;> rw [op]
  · exact ex_aux 0 (wcode w) 2 w ex l r x y 0 4 (.inl rfl)
  · exact ex_aux 0 (wcode w) 3 w ex l r x y 4 4 (.inr ⟨rfl,rfl⟩)

-- The transfer and execution lemmas quantify over any previous stage.
-- Use a zero stage for the per-instruction register-file harness.
def rocketPipe (ex : RocketExtra) (w : Word) (x y : Data) :=
  exOutput ex (transfer w (0,0,0,0,0,0,0,0,0) 0)
    (x.extractLsb' 0 2) (x.extractLsb' 2 62) (y.extractLsb' 0 2) (y.extractLsb' 2 62)

-- Check every ID control consumed by the subsequent MEM transition.
-- Other fields of the observation are retained for indexing only.
def retireCtrl (w : Word) (old : BitVec 12) : BitVec 12 :=
  let (wr,mem,csr,fp,jump,div) := rocketControl w (a w) 0
    (old.extractLsb' 2 1) (old.extractLsb' 5 1) (old.extractLsb' 9 3)
    (old.extractLsb' 8 1) (old.extractLsb' 7 1) (old.extractLsb' 4 1)
  let id := rocketD w
  csr ++ fp ++ jump ++ (id.extractLsb' 6 1) ++ mem ++ div ++ (id.extractLsb' 3 1) ++
    wr ++ (id.extractLsb' 0 2)

theorem retireCtrl_ok (w : Word) (old : BitVec 12)
    (ok : valid w ∨ validI w ∨ validW w) :
    retireCtrl w old = rocketD w := by
  simp only [valid,validI,validW,minor,top7,op7] at ok
  simp only [retireCtrl,rocketControl,rocketD,a]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end IntegerHW
