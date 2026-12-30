import RVWMOISA

/-! Decode the actual LW/SW words through the generated Sail dispatcher.
The RAM event supplies the instruction bits checked at the tap. -/
noncomputable section
namespace SailBridge.Litmus
open RVWMO LeanRV64D LeanRV64D.Functions
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem decoded (e : Op) : Sequence.Decoded (encoding e) := by
  unfold encoding
  split <;> split <;> sail_decode

def outcome (e : Op) (s : State) :=
  if e.store then (pure RETIRE_SUCCESS : SailM ExecutionResult) (advance s e)
  else commit (.Regidx 11) e.data s

theorem dispatch {e s} (ctx : Context e s) (act : Instruction e s) :
    (ext_decode (encoding e) >>= LeanRV64D.Functions.execute) s = outcome e s := by
  obtain ⟨i,h,eq⟩ := decoded e s ctx.profile
  rw [Sequence.bind_ok h,eq]
  unfold Instruction src baseReg at act
  unfold encoding outcome
  cases st : e.store <;> cases a : (e.addr.toNat == Competing.main) <;>
    simp only [st,a,Bool.false_eq_true,if_false,if_true] at act ⊢ <;> exact act

def Dispatched (es : List Op) : Prop :=
  ∀ pre e post, es = pre ++ e :: post → ∀ initialState,
    let s := pre.foldl advance (seed initialState zero (footprint es))
    Context e s → (ext_decode (encoding e) >>= LeanRV64D.Functions.execute) s = outcome e s

theorem run {es} (actions : Actions es) : Dispatched es := by
  intro pre e post h s _ ctx
  exact dispatch ctx (actions pre e post h s ctx)

end SailBridge.Litmus
