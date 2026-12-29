import IntegerDecoder
import ImmediateHW

noncomputable section
namespace SailBridge.Immediates
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence Registers
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

def aluOp (f : BitVec 3) : iop :=
  if f = 0 then .ADDI else if f = 2 then .SLTI else if f = 3 then .SLTIU
  else if f = 4 then .XORI else if f = 6 then .ORI else .ANDI

def instructionI (w : Word) : instruction :=
  let rs1 := regidx.Regidx (a w)
  let rd := regidx.Regidx (d w)
  if minor w = 1 then
    .SHIFTIOP (w.extractLsb' 20 6,rs1,rd,.SLLI)
  else if minor w = 5 then
    .SHIFTIOP (w.extractLsb' 20 6,rs1,rd,if w.getLsbD 30 then .SRAI else .SRLI)
  else .ITYPE (w.extractLsb' 20 12,rs1,rd,aluOp (minor w))

def runI (rs1 rd : regidx) (f : Fn) (y : Data) : SailM ExecutionResult := do
  let x ← rX_bits rs1
  wX_bits rd (result f x y)
  pure RETIRE_SUCCESS

theorem split3 : ∀ f : BitVec 3, f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨
    f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 := by decide

def ifn : iop → Fn
  | .ADDI => 0
  | .SLTI => 12
  | .SLTIU => 14
  | .XORI => 4
  | .ORI => 6
  | .ANDI => 7

def sfn : sop → Fn
  | .SLLI => 1
  | .SRLI => 5
  | .SRAI => 11

theorem generatedAlu (y : BitVec 12) (rs1 rd : regidx) (op : iop) :
    execute (.ITYPE (y,rs1,rd,op)) = runI rs1 rd (ifn op) (y.signExtend 64) := by
  change execute_ITYPE y rs1 rd op = _
  cases op <;> simp only [execute_ITYPE, bind_assoc, pure_bind, runI, ifn]
  all_goals try rfl
  have hu (x y : BitVec 64) : zopz0zI_u x y = x.ult y := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]
  simp only [hu]
  rfl

theorem generatedShift (w : Word) (rs1 rd : regidx) (op : sop) :
    execute (.SHIFTIOP (w.extractLsb' 20 6,rs1,rd,op)) = runI rs1 rd (sfn op) (imm w) := by
  have eq : w.extractLsb' 20 6 = (imm w).extractLsb' 0 6 := by unfold imm; bv_decide
  rw [eq]
  change execute_SHIFTIOP _ rs1 rd op = _
  have id6 (z : BitVec 6) : Sail.BitVec.extractLsb z ((↑Functions.log2_xlen : Int) - 1).toNat 0 = z := by
    change z.extractLsb' 0 6 = z
    simp
  cases op <;> simp only [execute_SHIFTIOP, id6, bind_assoc, pure_bind, runI, sfn]
  all_goals try rfl

theorem generatedI (w : Word) :
    execute (instructionI w) = runI (.Regidx (a w)) (.Regidx (d w)) (icode w) (imm w) := by
  unfold instructionI icode
  dsimp only
  split
  · rename_i h
    rw [generatedShift,h]; rfl
  · split
    · rename_i h
      rw [generatedShift,h]
      cases w.getLsbD 30 <;> rfl
    · rw [generatedAlu]
      rcases split3 (minor w) with h|h|h|h|h|h|h|h <;> first | contradiction | (rw [h]; rfl)

def encodeI (y : BitVec 12) (rs1 rd : BitVec 5) (op : iop) :=
  let f3 : BitVec 3 := match op with
    | .ADDI => 0
    | .SLTI => 2
    | .SLTIU => 3
    | .XORI => 4
    | .ORI => 6
    | .ANDI => 7
  y ++ (rs1 ++ (f3 ++ (rd ++ 0x13#7)))

def encodeShift (n : BitVec 6) (rs1 rd : BitVec 5) (op : sop) :=
  let f6 : BitVec 6 := match op with | .SRAI => 16 | _ => 0
  let f3 : BitVec 3 := match op with | .SLLI => 1 | _ => 5
  f6 ++ (n ++ (rs1 ++ (f3 ++ (rd ++ 0x13#7))))

theorem forwardI (y : BitVec 12) (rs1 rd : BitVec 5) (op : iop) :
    encdec_forwards (.ITYPE (y,.Regidx rs1,.Regidx rd,op)) =
    pure (encodeI y rs1 rd op) := by cases op <;> rfl

theorem forwardShift (n : BitVec 6) (rs1 rd : BitVec 5) (op : sop) :
    encdec_forwards (.SHIFTIOP (n,.Regidx rs1,.Regidx rd,op)) =
    pure (encodeShift n rs1 rd op) := by cases op <;> rfl

theorem encodedI (w : Word) (h : validI w) :
    encdec_forwards (instructionI w) = pure w := by
  unfold instructionI
  dsimp only
  split
  · rw [forwardShift]
    congr 1
    simp only [validI, minor, encodeShift, a, d] at *
    bv_decide
  · split
    · rw [forwardShift]
      congr 1
      cases e : w.getLsbD 30 <;> simp only [validI, minor, encodeShift, a, d] at * <;> bv_decide
    · rw [forwardI]
      congr 1
      rcases split3 (minor w) with f|f|f|f|f|f|f|f <;> first | contradiction | rw [f]
      all_goals
        simp [validI,minor,encodeI,aluOp,a,d] at *
        bv_decide

def iDatapath (env : UnitEnv) (w : Word) (m : Machine) : Data :=
  let x := m.reg (a w)
  let y := m.reg (b w)
  match env with
  | .boomUnit e => boomI e w x y
  | .rocketUnit e => (rocketI e w 0 (low x) (high x) 0 (low y) (high y)).2.2.2.2

theorem stepI (env : UnitEnv) (m : Machine) (s : State) (reg : Registers m s)
    (w : Word) (h : validI w) :
    execute (instructionI w) s =
      .ok RETIRE_SUCCESS (install (d w) (iDatapath env w m) s) := by
  rw [generatedI, runI, bind_ok (read_eq _ _ _ (reg (a w)))]
  cases env with
  | boomUnit e =>
    rw [iDatapath, boomI_ok e w h]
    exact commit_eq _ _ _
  | rocketUnit e =>
    rw [iDatapath, rocketI_ok e w h, unforwarded]
    exact commit_eq _ _ _

end SailBridge.Immediates
