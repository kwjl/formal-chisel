import WordHW

namespace IntegerHW
open IntegerViews
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

theorem response_ok (l : BitVec 2) (r : BitVec 3) (dw : BitVec 1) (fn : Fn)
    (x y i : Data) (mov rvc sfb : BitVec 1) (ex : BoomExtra) (short : BitVec 5) :
    boomResponse l r dw fn x y i mov rvc sfb ex.br ex.pred ex.alias ex.pc ex.lob
      ex.edge short ex.prs1 =
    (boomX l r dw fn x y i mov rvc sfb ex.br ex.pred ex.alias ex.pc ex.lob
      ex.edge short ex.prs1).2.2.2.2 := by rfl

theorem noBypass (x y : Data) (p q : BitVec 7) :
    boomSources 0 0 p q x y 0 0 0 0 0 0 0 0 0 0 0 0 = (x,y) := by
  simp only [boomSources,Prod.mk.injEq,Data]
  bv_decide

-- Start at the arbitration register, with controls from decode.
-- Advance through RRD and EX. The register-file harness supplies
-- architectural responses without forwarding, as on the Rocket path.
def pipe (ex : BoomExtra) (w : Word) (x y : Data) :=
  let (dw,fn,l,r,_,_,_,mov,sel,ip,p) := boomD w 0 0
  let (dw,fn,l,r,mov,rvc,sfb,p,sel) := boomRead dw fn l r mov 0 0 p sel
  let (dw,fn,l,r,mov,rvc,sfb,p,i) := boomTransfer dw fn l r mov rvc sfb p sel (ip.zeroExtend 64)
  let (x,y) := boomSources 0 0 ex.prs1 0 x y 0 0 0 0 0 0 0 0 0 0 0 0
  boomResponse l r dw fn x y i mov rvc sfb ex.br ex.pred ex.alias ex.pc ex.lob
    ex.edge p ex.prs1

theorem pipe_eq (ex : BoomExtra) (w : Word) (x y : Data) :
    pipe ex w x y =
    let (dw,fn,l,r,_,_,_,mov,sel,ip,p) := boomD w 0 0
    (boomX l r dw fn x y (boomImmediate sel p (ip.zeroExtend 64)) mov 0 0 ex.br ex.pred
      ex.alias ex.pc ex.lob ex.edge p ex.prs1).2.2.2.2 := by
  unfold pipe
  rw [noBypass]
  rfl

-- The residual immediate and pimm inputs are unobservable for
-- register operations. Only the expanded value matters for OP-IMM.
theorem aux_ok (ex : BoomExtra) (l : BitVec 2) (r : BitVec 3) (dw mov : BitVec 1)
    (fn : Fn) (x y i j : Data) (p : BitVec 5) (left : l = 0) (sel : r = 0 ∨ (r = 1 ∧ i = j)) :
    (boomX l r dw fn x y i mov 0 0 ex.br ex.pred ex.alias ex.pc ex.lob ex.edge p
      ex.prs1).2.2.2.2 =
    (boomX l r dw fn x y j mov 0 0 ex.br ex.pred ex.alias ex.pc ex.lob ex.edge ex.pimm
      ex.prs1).2.2.2.2 := by
  subst l
  rcases sel with rfl|⟨rfl,rfl⟩ <;> simp only [boomX] <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem pipe_R (ex : BoomExtra) (w : Word) (x y : Data) (h : valid w) :
    pipe ex w x y = boom ex w x y := by
  have dec := (decode_ok w h).1
  rw [pipe_eq,boom]
  unfold control at *
  generalize boomD w 0 0 = t at *
  obtain ⟨dw,fn,l,r,rs1,rs2,rd,mov,sel,ip,p⟩ := t
  simp only [Prod.mk.injEq] at dec
  exact aux_ok ex _ _ _ _ _ _ _ _ _ _ dec.2.2.1 (.inl dec.2.2.2.1)

theorem pipe_I (ex : BoomExtra) (w : Word) (x y : Data) (h : validI w) :
    pipe ex w x y = boomI ex w x y := by
  have dec := (decodeI_ok w h).1
  rw [pipe_eq,boomI]
  unfold icontrol at *
  generalize boomD w 0 0 = t at *
  obtain ⟨dw,fn,l,r,rs1,rs2,rd,mov,sel,ip,p⟩ := t
  simp only [Prod.mk.injEq] at dec
  exact aux_ok ex _ _ _ _ _ _ _ _ _ _ dec.2.2.1 (.inr ⟨dec.2.2.2.1,rfl⟩)

theorem pipe_W (ex : BoomExtra) (w : Word) (x y : Data) (h : validW w) :
    pipe ex w x y = boomW ex w x y := by
  have dec := (decodeW_ok w h).1
  rw [pipe_eq,boomW]
  unfold wcontrol at *
  generalize boomD w 0 0 = t at *
  obtain ⟨dw,fn,l,r,rs1,rs2,rd,mov,sel,ip,p⟩ := t
  simp only [Prod.mk.injEq] at dec
  apply aux_ok
  · exact dec.2.2.1
  rw [dec.2.2.2.1]
  split <;> simp

end IntegerHW
