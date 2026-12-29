import ImmediateDecoder
import WordHW

noncomputable section
namespace SailBridge.Words
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence Registers
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

def wrfn : ropw → Fn
  | .ADDW => 0
  | .SUBW => 10
  | .SLLW => 1
  | .SRLW => 5
  | .SRAW => 11

def wsfn : sopw → Fn
  | .SLLIW => 1
  | .SRLIW => 5
  | .SRAIW => 11

def wordAction (rs1 rd : regidx) (fn : Fn) (y : SailM Data) : SailM ExecutionResult := do
  let x ← rX_bits rs1
  let z ← y
  wX_bits rd (wresult fn x z)
  pure RETIRE_SUCCESS

theorem register (rs2 rs1 rd : regidx) (op : ropw) :
    execute (.RTYPEW (rs2,rs1,rd,op)) = wordAction rs1 rd (wrfn op) (rX_bits rs2) := by
  change execute_RTYPEW rs2 rs1 rd op = _
  cases op <;> simp only [execute_RTYPEW, pure_bind, wordAction, wrfn] <;> rfl

theorem shift (w : Word) (rs1 rd : regidx) (op : sopw) :
    execute (.SHIFTIWOP (b w,rs1,rd,op)) = wordAction rs1 rd (wsfn op) (pure (imm w)) := by
  have eq : b w = ((imm w).extractLsb' 0 32).extractLsb' 0 5 := by unfold imm b; bv_decide
  rw [eq]
  change execute_SHIFTIWOP _ rs1 rd op = _
  cases op <;> simp only [execute_SHIFTIWOP, pure_bind, wordAction, wsfn] <;> rfl

theorem add (w : Word) (rs1 rd : regidx) :
    execute (.ADDIW (w.extractLsb' 20 12,rs1,rd)) = wordAction rs1 rd 0 (pure (imm w)) := by
  have eq (x : Data) :
      Sail.BitVec.extractLsb (x + (imm w)) 31 0 =
      x.extractLsb' 0 32 + (imm w).extractLsb' 0 32 := by
    change (x + imm w).extractLsb' 0 32 = _
    bv_decide
  change execute_ADDIW _ rs1 rd = _
  simp only [execute_ADDIW, pure_bind, wordAction]
  have e : sign_extend (m := 64) (w.extractLsb' 20 12) = imm w := rfl
  simp only [e,eq]
  rfl

def instrW (w : Word) : instruction :=
  let rs1 := regidx.Regidx (a w)
  let rd := regidx.Regidx (d w)
  if op7 w = 0x1b then
    if minor w = 0 then .ADDIW (w.extractLsb' 20 12,rs1,rd)
    else .SHIFTIWOP (b w,rs1,rd,
      if minor w = 1 then .SLLIW else if top7 w = 0 then .SRLIW else .SRAIW)
  else .RTYPEW (.Regidx (b w),rs1,rd,
    if minor w = 0 then (if top7 w = 0 then .ADDW else .SUBW)
    else if minor w = 1 then .SLLW else if top7 w = 0 then .SRLW else .SRAW)

theorem generatedW (w : Word) (h : validW w) :
    execute (instrW w) = wordAction (.Regidx (a w)) (.Regidx (d w)) (wcode w)
      (if op7 w = 0x1b then pure (imm w) else rX_bits (.Regidx (b w))) := by
  unfold instrW
  dsimp only
  split
  ·
    split
    · rw [add]
      congr 1
      simp only [op7, minor, wcode, code, icode, Fn] at *
      bv_decide
    · rw [shift]
      congr 1
      split <;> try split
      all_goals
        simp only [validW, top7, op7, minor, wcode, code, icode, Fn, wsfn] at *
        bv_decide
  · rw [register]
    congr 1
    split <;> split <;> try split
    all_goals
      simp only [validW, top7, op7, minor, wcode, code, icode, Fn, wrfn] at *
      bv_decide

def wDatapath (env : UnitEnv) (w : Word) (m : Machine) : Data :=
  let x := m.reg (a w)
  let y := m.reg (b w)
  match env with
  | .boomUnit e => boomW e w x y
  | .rocketUnit e => (rocketW e w 0 (low x) (high x) 0 (low y) (high y)).2.2.2.2

theorem stepW (env : UnitEnv) (m : Machine) (s : State) (reg : Registers m s)
    (w : Word) (h : validW w) :
    execute (instrW w) s = .ok RETIRE_SUCCESS (install (d w) (wDatapath env w m) s) := by
  have eq : wDatapath env w m = wresult (wcode w) (m.reg (a w)) (wrhs w (m.reg (b w))) := by
    cases env with
    | boomUnit e => exact boomW_ok _ _ h _ _
    | rocketUnit e =>
      rw [wDatapath,rocketW_ok e w h,unforwarded,unforwarded]
  rw [eq,generatedW w h,wordAction,bind_ok (read_eq _ _ _ (reg (a w))),wrhs]
  split
  · rw [pure_bind]
    exact commit_eq _ _ _
  · rw [bind_ok (read_eq _ _ _ (reg (b w)))]
    exact commit_eq _ _ _

def encodeW (rs2 rs1 rd : BitVec 5) (op : ropw) :=
  let f7 : BitVec 7 := match op with | .SRAW | .SUBW => 32 | _ => 0
  let f3 : BitVec 3 := match op with | .SLLW => 1 | .SUBW | .ADDW => 0 | _ => 5
  f7 ++ (rs2 ++ (rs1 ++ (f3 ++ (rd ++ 0x3b#7))))

def encodeSW (n rs1 rd : BitVec 5) (op : sopw) :=
  let f7 : BitVec 7 := match op with | .SRAIW => 32 | _ => 0
  let f3 : BitVec 3 := match op with | .SLLIW => 1 | _ => 5
  f7 ++ (n ++ (rs1 ++ (f3 ++ (rd ++ 0x1b#7))))

theorem encodedW (w : Word) (h : validW w) :
    encdec_forwards (instrW w) = pure w := by
  have r (op : ropw) :
      encdec_forwards (.RTYPEW (.Regidx (b w),.Regidx (a w),.Regidx (d w),op)) =
      pure (encodeW (b w) (a w) (d w) op) := by cases op <;> rfl
  have s (op : sopw) :
      encdec_forwards (.SHIFTIWOP (b w,.Regidx (a w),.Regidx (d w),op)) =
      pure (encodeSW (b w) (a w) (d w) op) := by cases op <;> rfl
  have i : encdec_forwards (.ADDIW (w.extractLsb' 20 12,.Regidx (a w),.Regidx (d w))) =
      pure (w.extractLsb' 20 12 ++ (a w ++ (0#3 ++ (d w ++ 0x1b#7)))) := rfl
  unfold instrW
  dsimp only
  split
  · split
    · rw [i]
      congr 1
      simp only [op7,minor,a,d] at *
      bv_decide
    · rw [s]
      congr 1
      split <;> try split
      all_goals
        simp only [validW,top7,op7,minor,a,b,d,encodeSW] at *
        bv_decide
  · rw [r]
    congr 1
    split <;> split <;> try split
    all_goals
      delta encodeW
      dsimp only
      simp only [validW,top7,op7,minor,a,b,d] at *
      bv_decide

end SailBridge.Words
