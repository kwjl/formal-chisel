import Sequence
import LeanRV64D.DecodeExt

/-! The extension guards of the generated decoder run in a concrete
    machine-mode CSR profile. Each distinct program word gets a kernel
    proof against the full decoder and instruction dispatch. -/
noncomputable section
namespace SailBridge.Sequence
open RVFI LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 extension

set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

structure Profile (s : State) : Prop where
  machine : s.regs.get? .cur_privilege = some .Machine
  cfg : s.regs.get? .mseccfg = some 0
  compressed : ∃ v, s.regs.get? .misa = some v ∧ _get_Misa_C v = 1#1

theorem read_reg {s : State} {reg : Register} {v : RegisterType reg}
    (ok : s.regs.get? reg = some v) : readReg reg s = .ok v s := by
  unfold readReg PreSail.readReg
  have hget : (get : SailM State) s = .ok s s := rfl
  rw [bind_ok hget, ok]
  rfl

theorem pause_enabled (s : State) :
    currentlyEnabled Ext_Zihintpause s = .ok true s := by
  rw [currentlyEnabled, hartSupports]; rfl

theorem Profile.no_landing_pad {s : State} (profile : Profile s) :
    currentlyEnabled Ext_Zicfilp s = .ok false s := by
  rw [currentlyEnabled, currentlyEnabled, hartSupports, hartSupports, pure_bind,
    bind_ok (read_reg profile.machine), get_xLPE, bind_assoc, bind_ok (read_reg profile.cfg)]
  rfl

theorem Profile.cfi_idle {s : State} (profile : Profile s) (rs1 : regidx) :
    update_elp_state rs1 s = .ok () s := by
  rw [update_elp_state, bind_ok profile.no_landing_pad]
  rfl

theorem Profile.zca {s : State} (profile : Profile s) :
    currentlyEnabled Ext_Zca s = .ok true s := by
  obtain ⟨_, csr, flag⟩ := profile.compressed
  rw [currentlyEnabled, currentlyEnabled, hartSupports, bind_assoc, bind_ok (read_reg csr), flag]
  cases hartSupports Ext_C <;> rfl

private theorem lifted {α : Type} (a : SailM α) :
    ExceptT.run (liftM a : SailME ExecutionResult α) = (a >>= fun x => pure (Except.ok x)) := by rfl

theorem Profile.jump {s : State} (profile : Profile s) (target : BitVec 64)
    (even : Sail.BitVec.access target 0 = 0#1) :
    jump_to target s = .ok RETIRE_SUCCESS {s with regs := s.regs.insert .nextPC target} := by
  simp only [jump_to, ext_control_check_pc, even, beq_self_eq_true, PreSail.assert,
    pure_bind, if_true, SailME.run, PreSail.PreSailME.run]
  simp only [ExceptT.run_bind, bind_assoc, lifted, pure_bind, bind_ok profile.zca]
  simp only [show Functions.not true = false from rfl, Bool.and_false, Bool.false_eq_true, if_false]
  rfl

-- Isolate the first nontrivial extension checks in the generated decoder.
-- The remaining continuation is inferred by unification against ext_decode.
-- If this factor ceases to be definitionally equal to the actual guard,
-- or a different earlier entry wins, the per-word proof fails.
def upperGuard (w : BitVec 32) : SailM (Option instruction) := do
  if (← currentlyEnabled Ext_Zihintpause) && w == 0x0100000F then pure (some (.PAUSE ()))
  else if (← currentlyEnabled Ext_Zicfilp) && w.extractLsb' 0 12 == 0x017 then
    pure (some (.LPAD (w.extractLsb' 12 20)))
  else if encdec_reg_backwards_matches (w.extractLsb' 7 5) &&
      encdec_uop_backwards_matches (w.extractLsb' 0 7) then
    let rd ← encdec_reg_backwards (w.extractLsb' 7 5)
    let op ← encdec_uop_backwards (w.extractLsb' 0 7)
    pure (some (.UTYPE (w.extractLsb' 12 20,rd,op)))
  else pure none

def upperResult (w : BitVec 32) : Option instruction :=
  if w.extractLsb' 0 7 = 0x17 then
    some (.UTYPE (w.extractLsb' 12 20, .Regidx (w.extractLsb' 7 5), .AUIPC))
  else none

theorem Profile.guard {s : State} (profile : Profile s) (w : BitVec 32)
    (notPause : (true && w == 0x0100000F) = false)
    (result : (if encdec_reg_backwards_matches (w.extractLsb' 7 5) &&
        encdec_uop_backwards_matches (w.extractLsb' 0 7) then do
          let rd ← encdec_reg_backwards (w.extractLsb' 7 5)
          let op ← encdec_uop_backwards (w.extractLsb' 0 7)
          pure (some (instruction.UTYPE (w.extractLsb' 12 20,rd,op)))
        else pure none) s = .ok (upperResult w) s) :
    upperGuard w s = .ok (upperResult w) s := by
  unfold upperGuard
  rw [bind_ok (pause_enabled s), notPause, if_neg (by decide : ¬false = true),
    bind_ok profile.no_landing_pad]
  exact result

theorem bind_step {α : Type} {a : SailM α} {s : State} {v : α}
    (ha : a s = .ok v s) {k : α → SailM instruction}
    {inst : instruction} (h : k v s = .ok inst s) :
    (a >>= k) s = .ok inst s := (bind_ok ha k).trans h

def stub (w : BitVec 32) : Event := ⟨0,0,w,0,0,0,0,0,0,0⟩

def Decoded (w : BitVec 32) : Prop :=
  ∀ s, Profile s → ∃ i, ext_decode w s = .ok i s ∧ execute i = action (stub w) (decode w)

theorem dispatch (e : Event) (op : Op) : action (stub e.insn) op = action e op := by
  cases op <;> rfl

theorem Decoded.exec {e : Event} (d : Decoded e.insn) {s : State} (p : Profile s) :
    (ext_decode e.insn >>= execute) s = action e (decode e.insn) s := by
  obtain ⟨i, decode_ok, execute_ok⟩ := d s p
  rw [bind_ok decode_ok, execute_ok, dispatch]

-- Factor three bind nodes out of the generated decoder *once*.
-- The rfl goals infer the actual continuations and simultaneously prove
-- their identity with the imported definition. Keeping those proof terms
-- shared avoids rechecking a large continuation at every static word.
structure Factor (f : SailM instruction) where
  guard : SailM (Option instruction)
  more : Option instruction → SailM instruction
  eq : f = (guard >>= more)
def firstGuard (w : BitVec 32) : Factor (ext_decode w) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try rfl
def secondGuard (w : BitVec 32) : Factor ((firstGuard w).more none) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try rfl
def thirdGuard (w : BitVec 32) : Factor ((secondGuard w).more none) := by
  refine ⟨upperGuard w, ?_, ?_⟩
  all_goals try rfl

theorem decoded_of (w : BitVec 32)
    (h1 : (firstGuard w).guard = pure none)
    (h2 : (secondGuard w).guard = pure none)
    (h3 : ∀ s, Profile s → upperGuard w s = .ok (upperResult w) s)
    (h4 : ∀ s, ∃ i, (thirdGuard w).more (upperResult w) s = .ok i s ∧
      execute i = action (stub w) (decode w)) : Decoded w := by
  intro s p
  rw [(firstGuard w).eq,h1,pure_bind,(secondGuard w).eq,h2,pure_bind,(thirdGuard w).eq]
  obtain ⟨i, hi, he⟩ := h4 s
  exact ⟨i, bind_step (h3 s p) hi, he⟩

macro "sail_decode" : tactic => `(tactic|
  (refine decoded_of _ rfl rfl (fun _ p => p.guard _ rfl rfl) ?_
   intro s
   refine ⟨?_, ?_, ?_⟩
   all_goals try rfl))

end SailBridge.Sequence
