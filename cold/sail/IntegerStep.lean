import IntegerHW
import Decode

/-! For every valid register-register word, the selected Sail constructor
    encodes back to that word. The generated action then agrees with each
    translated datapath on a reference register file. -/
noncomputable section
namespace SailBridge.Registers
open LeanRV64D LeanRV64D.Functions IntegerHW
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

def fn : rop → Fn
  | .ADD => 0
  | .SUB => 10
  | .SLL => 1
  | .SLT => 12
  | .SLTU => 14
  | .XOR => 4
  | .SRL => 5
  | .SRA => 11
  | .OR => 6
  | .AND => 7

def eval (rs2 rs1 rd : regidx) (op : rop) : SailM ExecutionResult := do
  let x ← rX_bits rs1
  let y ← rX_bits rs2
  wX_bits rd (result (fn op) x y)
  pure RETIRE_SUCCESS

theorem generated (rs2 rs1 rd : regidx) (op : rop) :
    execute_RTYPE rs2 rs1 rd op = eval rs2 rs1 rd op := by
  cases op <;> simp only [execute_RTYPE, bind_assoc, pure_bind, eval, fn]
  all_goals try rfl
  have h (x y : BitVec 64) : zopz0zI_u x y = x.ult y := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]
  simp only [h]
  rfl

def operation (f : Fn) : rop :=
  if f = 0 then .ADD else if f = 10 then .SUB else if f = 1 then .SLL
  else if f = 12 then .SLT else if f = 14 then .SLTU else if f = 4 then .XOR
  else if f = 5 then .SRL else if f = 11 then .SRA else if f = 6 then .OR else .AND

theorem code_op (w : Word) : fn (operation (code w)) = code w := by
  have split : ∀ f : BitVec 3, f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨
      f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 := by decide
  unfold code
  cases w.getLsbD 30 <;> rcases split (minor w) with h|h|h|h|h|h|h|h <;> rw [h] <;> rfl

def action (w : Word) :=
  execute_RTYPE (.Regidx (b w)) (.Regidx (a w)) (.Regidx (d w)) (operation (code w))

def instructionOf (w : Word) : instruction :=
  .RTYPE (.Regidx (b w), .Regidx (a w), .Regidx (d w), operation (code w))

def encode (rs2 rs1 rd : BitVec 5) (o : rop) :=
  let f7 : BitVec 7 := if fn o = 10 ∨ fn o = 11 then 0x20 else 0
  let f3 : BitVec 3 := match o with
    | .ADD | .SUB => 0
    | .SLL => 1
    | .SLT => 2
    | .SLTU => 3
    | .XOR => 4
    | .SRL | .SRA => 5
    | .OR => 6
    | .AND => 7
  f7 ++ (rs2 ++ (rs1 ++ (f3 ++ (rd ++ 0x33#7))))

theorem forward (rs2 rs1 rd : BitVec 5) (o : rop) :
    encdec_forwards (.RTYPE (.Regidx rs2,.Regidx rs1,.Regidx rd,o)) =
    pure (encode rs2 rs1 rd o) := by
  cases o <;> rfl

theorem encoded (w : Word) (h : valid w) :
    encdec_forwards (instructionOf w) = pure w ∧ execute (instructionOf w) = action w := by
  refine ⟨?_, rfl⟩
  rw [instructionOf, forward]
  congr 1
  generalize g : operation (code w) = o
  have hc := code_op w
  rw [g] at hc
  simp only [valid, minor] at h
  cases o <;> simp only [encode, fn, code, minor, a, b, d, Fn] at * <;>
    bv_decide

theorem evaluated (m : Sequence.Machine) (s : State) (reg : Sequence.Registers m s) (w : Word) :
    action w s = .ok RETIRE_SUCCESS
      (Sequence.install (d w) (result (code w) (m.reg (a w)) (m.reg (b w))) s) := by
  rw [action, generated, eval, Sequence.bind_ok (Sequence.read_eq _ _ _ (reg (a w))),
    Sequence.bind_ok (Sequence.read_eq _ _ _ (reg (b w))), code_op]
  exact Sequence.commit_eq _ _ _

theorem boom_step (ex : BoomExtra) (m : Sequence.Machine) (s : State)
    (reg : Sequence.Registers m s) (w : Word) (h : valid w) :
    action w s = .ok RETIRE_SUCCESS
      (Sequence.install (d w) (boom ex w (m.reg (a w)) (m.reg (b w))) s) := by
  rw [evaluated m s reg, boom_ok _ _ _ _ h]
  intro z
  rw [z]
  exact Option.some.inj (reg 0).symm

theorem rocket_step (ex : RocketExtra) (m : Sequence.Machine) (s : State)
    (reg : Sequence.Registers m s) (w : Word) (h : valid w)
    (u : BitVec 1) (l : BitVec 2) (hi : BitVec 62)
    (v : BitVec 1) (r : BitVec 2) (k : BitVec 62)
    (left : bypass u l hi ex.mem ex.wb ex.cache = m.reg (a w))
    (right : bypass v r k ex.mem ex.wb ex.cache = m.reg (b w)) :
    action w s = .ok RETIRE_SUCCESS
      (Sequence.install (d w) (rocket ex w (code w) u l hi v r k).2.2.2.2 s) := by
  rw [evaluated m s reg, rocket_ok _ _ h, left, right]

-- A register-file harness, with a fresh arbitrary environment on each
-- instruction. Rocket's high/low EX register fields hold unforwarded data.
-- The single-step result above also covers arbitrary bypass selections.
def low (x : Data) := x.extractLsb' 0 2
def high (x : Data) := x.extractLsb' 2 62

theorem unforwarded (x : Data) (e : RocketExtra) :
    bypass 0 (low x) (high x) e.mem e.wb e.cache = x := by
  simp only [bypass, low, high, if_true]
  bv_decide

inductive UnitEnv where
  | boomUnit (env : BoomExtra)
  | rocketUnit (env : RocketExtra)

def datapath (env : UnitEnv) (w : Word) (m : Sequence.Machine) : Data :=
  let x := m.reg (a w)
  let y := m.reg (b w)
  match env with
  | .boomUnit e => boom e w x y
  | .rocketUnit e => (rocket e w (code w) 0 (low x) (high x) 0 (low y) (high y)).2.2.2.2

def write (m : Sequence.Machine) (rd : BitVec 5) (v : Data) : Sequence.Machine :=
  {m with reg := fun r => if r ≠ 0 ∧ rd = r then v else m.reg r}

def ProgramOK (m : Sequence.Machine) (s : State) : List (Word × UnitEnv) → Prop
  | [] => Sequence.Registers m s
  | (w, env) :: ws =>
    let v := datapath env w m
    let t := Sequence.install (d w) v s
    encdec_forwards (instructionOf w) = pure w ∧
    execute (instructionOf w) s = .ok RETIRE_SUCCESS t ∧
    Sequence.Registers (write m (d w) v) t ∧ ProgramOK (write m (d w) v) t ws

theorem sequence_ok (ws : List (Word × UnitEnv)) (m : Sequence.Machine) (s : State)
    (regs : Sequence.Registers m s) (ok : ∀ i ∈ ws, valid i.1) :
    ProgramOK m s ws := by
  induction ws generalizing m s with
  | nil => exact regs
  | cons i ws ih =>
    obtain ⟨w, env⟩ := i
    have h : valid w := ok (w, env) (.head _)
    have step : action w s = .ok RETIRE_SUCCESS
        (Sequence.install (d w) (datapath env w m) s) := by
      cases env with
      | boomUnit e => exact boom_step e m s regs w h
      | rocketUnit e =>
        exact rocket_step e m s regs w h _ _ _ _ _ _
          (unforwarded _ e) (unforwarded _ e)
    have next : Sequence.Registers (write m (d w) (datapath env w m))
        (Sequence.install (d w) (datapath env w m) s) := by
      intro r
      rw [Sequence.installed, regs, write]
      dsimp
      split <;> rfl
    exact ⟨(encoded _ h).1, by rw [(encoded _ h).2, step],
      next, ih _ _ next (fun i t => ok i (.tail _ t))⟩

end SailBridge.Registers
