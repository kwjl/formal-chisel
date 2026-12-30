import SailAtomISA
import SailAtomLR

/-! Per-word kernel checks of the generated Sail decoder and dispatcher.
These are the observed RV64 atomic instructions with x5 as base,
x11 as data and x12 as destination. -/
noncomputable section
namespace SailBridge.SailAtom
open LeanRV64D LeanRV64D.Functions
open Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem checkWord (dispatch : instruction → SailM ExecutionResult) (w : BitVec 32) {s : State} (_p : Profile s)
    (act : SailM ExecutionResult)
    (h1 : (firstGuard w).guard = pure none)
    (h2 : (secondGuard w).guard = pure none)
    (h3 : upperGuard w s = .ok (upperResult w) s)
    (h4 : ∃ i, (thirdGuard w).more (upperResult w) s = .ok i s ∧ dispatch i = act) :
    (ext_decode w >>= dispatch) s = act s := by
  obtain ⟨i,dec,run⟩ := h4
  have d : ext_decode w s = .ok i s := by
    rw [(firstGuard w).eq,h1,pure_bind,(secondGuard w).eq,h2,pure_bind,(thirdGuard w).eq]
    exact bind_step h3 dec
  rw [bind_ok d,run]

def Enabled (s : State) := ∃ v, s.regs.get? .misa = some v ∧ _get_Misa_A v = 1#1

theorem Enabled.a {s : State} (h : Enabled s) :
    currentlyEnabled .Ext_A s = .ok true s := by
  obtain ⟨v,read,enabled⟩ := h
  rw [currentlyEnabled,hartSupports,bind_ok (read_reg read),enabled]
  rfl

theorem Enabled.lrsc {s : State} (h : Enabled s) :
    currentlyEnabled .Ext_Zalrsc s = .ok true s := by
  rw [currentlyEnabled,hartSupports,bind_ok h.a]
  rfl

theorem Enabled.zaamo {s : State} (h : Enabled s) :
    currentlyEnabled .Ext_Zaamo s = .ok true s := by
  rw [currentlyEnabled,hartSupports,bind_ok h.a]
  rfl

theorem Enabled.add {s : State} (h : Enabled s) :
    amo_encoding_valid 8 .AMOADD (.Regidx 11) (.Regidx 12) s = .ok true s := by
  simp only [amo_encoding_valid, show (amoop.AMOADD == amoop.AMOCAS) = false from rfl,
    Bool.false_eq_true,if_false,bind_ok h.zaamo]
  rfl

-- Reduce through the pure opcode guards, then expose the guarded
-- bind's first argument to discharge the misa.A check. The final
-- rfl checks the decoded fields and generated dispatch in the kernel.
macro "dispatch_atom " p:term:max i:term:max en:term:max : tactic => `(tactic|
  (refine checkWord _ _ $p _ rfl rfl (Profile.guard $p _ rfl rfl) ⟨$i, ?_, rfl⟩
   conv => lhs; whnf
   conv => lhs; arg @5; whnf
   erw [($en)]
   rfl))

theorem addD {s : State} (p : Sequence.Profile s) (h : Enabled s) :
    (ext_decode 0x00b2b62f >>= execute) s =
      execute_AMO .AMOADD false false (.Regidx 11) (.Regidx 5) 8 (.Regidx 12) s := by
  dispatch_atom p (.AMO (.AMOADD,false,false,.Regidx 11,.Regidx 5,8,.Regidx 12)) h.add

theorem lrD {s : State} (p : Sequence.Profile s) (h : Enabled s) :
    (ext_decode 0x1002b62f >>= execute) s =
      execute_LOADRES false false (.Regidx 5) 8 (.Regidx 12) s := by
  dispatch_atom p (.LOADRES (false,false,.Regidx 5,8,.Regidx 12)) h.lrsc

theorem scD {s : State} (p : Sequence.Profile s) (h : Enabled s) :
    (ext_decode 0x18b2b62f >>= execute) s =
      execute_STORECON false false (.Regidx 11) (.Regidx 5) 8 (.Regidx 12) s := by
  dispatch_atom p (.STORECON (false,false,.Regidx 11,.Regidx 5,8,.Regidx 12)) h.lrsc

theorem scWithD (probe : Probe) {s : State} (p : Sequence.Profile s) (h : Enabled s) :
    (ext_decode 0x18b2b62f >>= executeWith probe) s =
      storeWith probe false false (.Regidx 11) (.Regidx 5) 8 (.Regidx 12) s := by
  dispatch_atom p (.STORECON (false,false,.Regidx 11,.Regidx 5,8,.Regidx 12)) h.lrsc

end SailBridge.SailAtom
