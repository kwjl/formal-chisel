import IntegerChecks
import PipelineHW
import RocketHW
import WordDecoder

/-! Arbitrarily interleave all four integer opcode families across both
    translated execution paths. The harness supplies register values and
    nonexceptional pipeline controls. No program image or trace is needed. -/
noncomputable section
namespace SailBridge.Mixed
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence Registers Immediates Words
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

def legal (w : Word) := valid w ∨ (validI w ∧ prefetch w = false) ∨ validW w

def unit (env : UnitEnv) (w : Word) (m : Machine) : Data :=
  if op7 w = 0x33 then datapath env w m
  else if op7 w = 0x13 then iDatapath env w m
  else wDatapath env w m

def alu (env : UnitEnv) (w : Word) (m : Machine) : Data :=
  match env with
  | .boomUnit e => pipe e w (m.reg (a w)) (m.reg (b w))
  | .rocketUnit e => rocketPipe e w (m.reg (a w)) (m.reg (b w))

theorem alu_ok (env : UnitEnv) (w : Word) (m : Machine) (h : legal w) :
    alu env w m = unit env w m := by
  cases env with
  | rocketUnit e =>
    rcases h with reg|⟨im,_⟩|word
    · have op : op7 w = 0x33 := reg.1
      rw [alu,rocketPipe,unit,op,exR w reg]
      rfl
    · have op : op7 w = 0x13 := im.1
      rw [alu,rocketPipe,unit,op,exI w im]
      rfl
    · have old : op7 w ≠ 0x33 ∧ op7 w ≠ 0x13 := by
        rcases word.1 with e|e <;> simp [e]
      rw [alu,rocketPipe,unit,if_neg old.1,if_neg old.2,exW w word]
      rfl
  | boomUnit e =>
    rcases h with reg|⟨im,_⟩|word
    · have op : op7 w = 0x33 := reg.1
      simp only [alu,unit,op,if_true,datapath,pipe_R e w _ _ reg]
    · have op : op7 w = 0x13 := im.1
      rw [alu,unit,op,pipe_I e w _ _ im]
      rfl
    · have old : op7 w ≠ 0x33 ∧ op7 w ≠ 0x13 := by
        rcases word.1 with e|e <;> simp [e]
      simp only [alu,unit,old.1,old.2,if_false,wDatapath,pipe_W e w _ _ word]

def canonical (w : Word) : instruction :=
  if op7 w = 0x33 then instructionOf w
  else if op7 w = 0x13 then instructionI w
  else instrW w

def controls (w : Word) : BitVec 12 := if op7 w = 0x13 ∨ op7 w = 0x1b then 5 else 7

theorem step (env : UnitEnv) (w : Word) (h : legal w) (m : Machine) (s : State)
    (state : StateOK m s) :
    IntegerViews.rocketD w = controls w ∧ encdec_forwards (canonical w) = pure w ∧
    (ext_decode w >>= execute) s =
      .ok RETIRE_SUCCESS (install (d w) (alu env w m) s) := by
  rw [alu_ok env w m h]
  rcases h with reg|⟨im,plain⟩|word
  · have one := sequence_ok [(w,env)] m s state.regs (by
      intro j hj
      simp only [List.mem_singleton] at hj
      exact hj.symm ▸ reg)
    simp only [ProgramOK] at one
    have op : op7 w = 0x33 := reg.1
    simp only [unit,canonical,op,if_true]
    exact ⟨(decode_ok w reg).2.trans (by rw [controls,op]; rfl),one.1,
      (decoded w reg s state.profile m state.regs).trans one.2.1⟩
  · have op : op7 w = 0x13 := im.1
    simp [unit,canonical,controls,op]
    exact ⟨(decodeI_ok w im).2,encodedI w im,
      (bind_ok (decodeI w im plain s state.profile) execute).trans (stepI env m s state.regs w im)⟩
  · have old : op7 w ≠ 0x33 ∧ op7 w ≠ 0x13 := by
      rcases word.1 with e|e <;> simp [e]
    simp only [unit,canonical,old.1,old.2,if_false]
    refine ⟨(decodeW_ok w word).2.trans ?_,encodedW w word,
      (bind_ok (decodeW w word s state.profile) execute).trans (stepW env m s state.regs w word)⟩
    simp only [controls,old.2,false_or]

def Dispatched (m : Machine) (s : State) : List (Word × UnitEnv) → Prop
  | [] => StateOK m s
  | (w, env) :: ws =>
    let v := alu env w m
    let t := install (d w) v s
    let n := {Registers.write m (d w) v with pc := m.pc + 4}
    IntegerViews.rocketD w = controls w ∧ encdec_forwards (canonical w) = pure w ∧
    (ext_decode w >>= execute) s = .ok RETIRE_SUCCESS t ∧
    advancePC t = .ok () (nextState t) ∧
    StateOK n (nextState t) ∧ Dispatched n (nextState t) ws

theorem dispatch (ws : List (Word × UnitEnv)) (m : Machine) (s : State)
    (state : StateOK m s) (ok : ∀ i ∈ ws, legal i.1) :
    Dispatched m s ws := by
  induction ws generalizing m s with
  | nil => exact state
  | cons i ws ih =>
    obtain ⟨w,env⟩ := i
    obtain ⟨id,enc,run⟩ := step env w (ok (w,env) (.head _)) m s state
    let v := alu env w m
    let n := {Registers.write m (d w) v with pc := m.pc + 4}
    have npc : (install (d w) v s).regs.get? .nextPC = some (m.pc + 4) :=
      (install_next _ _).trans state.next
    have registers : Registers (Registers.write m (d w) v) (install (d w) v s) := by
      intro r
      rw [installed, state.regs, Registers.write]
      dsimp
      split <;> rfl
    have next : StateOK n (nextState (install (d w) v s)) := by
      unfold nextState
      rw [npc]
      exact prepared n (state.profile.install _ _) registers
    exact ⟨id,enc,run,advancePC_ok _ _ npc,next,ih _ _ next (fun i t => ok i (.tail _ t))⟩

theorem mixed_program (ws : List (Word × UnitEnv)) (m : Machine)
    (zero : m.reg 0 = 0) (words : ∀ i ∈ ws, legal i.1) :
    Dispatched m (setupState m) ws :=
  dispatch _ _ _ (setupState_ok m zero) words

-- Immediate and word-mode operands in the corrupted execution muxes.
example :
    (IntegerViews.rocketX 1 0 1 3 4 0x00308093 0 0 0 1 0 0 2 0 0 0 0).2.2.2.2 = 4 ∧
    (IntegerFaults.rocketX 1 0 1 3 4 0x00308093 0 0 0 1 0 0 2 0 0 0 0).2.2.2.2 = 5 := by decide

example :
    (IntegerViews.boomX 0 0 0 0 0x7fffffff 1 0 0 0 0 0 0 0 0 0 0 0 0).2.2.2.2 =
      0xffffffff80000000 ∧
    (IntegerFaults.boomX 0 0 0 0 0x7fffffff 1 0 0 0 0 0 0 0 0 0 0 0 0).2.2.2.2 = 2 := by decide

-- A short immediate with sign bit set is -1. The mutated BOOM immediate
-- path returns 31 instead, even though the ALU operands are unchanged.
example : IntegerViews.boomImmediate 5 31 0 = 0xffffffffffffffff ∧
    IntegerFaults.boomImmediate 5 31 0 = 31 := by decide

-- A shift of 32 is legal in SLLI but reserved in SLLIW. ORI x0,x0,1
-- takes the prefetch path and must not enter the plain integer theorem.
example : validI 0x02009093 ∧ ¬validW 0x0200909b ∧ ¬legal 0x00106013 := by
  unfold legal validI validW valid
  decide

end SailBridge.Mixed
