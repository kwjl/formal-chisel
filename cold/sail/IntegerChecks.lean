import MachineState
import IntegerDecoder
import IntegerFaults

/-! Exercise the actual backwards decoder in addition to the universal
    forward encoding theorem. Both mutant modules are re-imported RTL. -/
noncomputable section
namespace SailBridge.Registers
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

-- Feed instruction words directly to the Sail decoder. Advance the
-- generated PC and nextPC registers after every successful operation.
def Dispatched (m : Machine) (s : State) : List (Word × UnitEnv) → Prop
  | [] => StateOK m s
  | (w, env) :: ws =>
    let v := datapath env w m
    let t := install (d w) v s
    let n := {write m (d w) v with pc := m.pc + 4}
    (ext_decode w >>= execute) s = .ok RETIRE_SUCCESS t ∧
    advancePC t = .ok () (nextState t) ∧
    StateOK n (nextState t) ∧ Dispatched n (nextState t) ws

theorem dispatch_ok (ws : List (Word × UnitEnv)) (m : Machine) (s : State)
    (state : StateOK m s) (ok : ∀ i ∈ ws, valid i.1) :
    Dispatched m s ws := by
  induction ws generalizing m s with
  | nil => exact state
  | cons i ws ih =>
    obtain ⟨w, env⟩ := i
    have h : valid w := ok (w, env) (.head _)
    have one := sequence_ok [(w, env)] m s state.regs (by
      intro j hj
      simp only [List.mem_singleton] at hj
      exact hj.symm ▸ h)
    simp only [ProgramOK] at one
    let v := datapath env w m
    let n := {write m (d w) v with pc := m.pc + 4}
    have npc : (install (d w) v s).regs.get? .nextPC = some (m.pc + 4) :=
      (install_next _ _).trans state.next
    have next : StateOK n (nextState (install (d w) v s)) := by
      unfold nextState
      rw [npc]
      exact prepared n (state.profile.install _ _) one.2.2.1
    exact ⟨(decoded w h s state.profile m state.regs).trans one.2.1,
      advancePC_ok _ _ npc, next, ih _ _ next (fun i t => ok i (.tail _ t))⟩

theorem register_program (ws : List (Word × UnitEnv)) (m : Machine)
    (zero : m.reg 0 = 0) (words : ∀ i ∈ ws, valid i.1) :
    Dispatched m (setupState m) ws :=
  dispatch_ok _ _ _ (setupState_ok m zero) words

-- Both faulty designs route rs2 to the left operand. ADD(1,2) becomes
-- ADD(2,2). Require both a working good design and a concrete witness
-- of the error in the translated bad design.
example :
    (IntegerViews.boomX 0 0 1 0 1 2 0 0 0 0 0 0 0 0 0 0 0 0).2.2.2.2 = 3 ∧
    (IntegerFaults.boomX 0 0 1 0 1 2 0 0 0 0 0 0 0 0 0 0 0 0).2.2.2.2 = 4 := by decide

example :
    (IntegerViews.rocketX 1 0 1 2 0 0x002080b3 0 0 0 1 0 0 2 0 0 0 0).2.2.2.2 = 3 ∧
    (IntegerFaults.rocketX 1 0 1 2 0 0x002080b3 0 0 0 1 0 0 2 0 0 0 0).2.2.2.2 = 4 := by decide

end SailBridge.Registers
