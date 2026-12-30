import Lean.Elab.Term
import MemoryAddress

/-! Expose one external Sail hook as a parameter without rewriting the
generated instruction. Lean kernel-checks the new terms and checks that
supplying the original hook recovers each original definition by rfl. -/
noncomputable section
namespace SailBridge.SailAtom

open Lean Elab Term in
elab "bind_hook " source:ident " replacing " callee:ident " by " arg:term : term => do
  let .defnInfo src ← getConstInfo (← resolveGlobalConstNoOverload source)
    | throwError "expected a Sail definition"
  let old ← resolveGlobalConstNoOverload callee
  unless src.value.find? (·.isConstOf old) |>.isSome do
    throwError "missing call to {old} in {src.name}"
  let newTerm ← elabTermEnsuringType arg (some (← getConstInfo old).type)
  return src.value.replace fun e => if e.isConstOf old then some newTerm else none

open LeanRV64D LeanRV64D.Functions
abbrev Probe := ∀ [a : Sail.ConcurrencyInterfaceV1.Arch], a.pa → Bool

def addressWith (probe : Probe) :=
  bind_hook vmem_write_addr replacing match_reservation by @probe

def writeWith (probe : Probe) :=
  bind_hook vmem_write replacing vmem_write_addr by addressWith probe

def storeWith (probe : Probe) :=
  bind_hook execute_STORECON replacing vmem_write by writeWith probe

def executeWith (probe : Probe) :=
  bind_hook execute replacing execute_STORECON by storeWith probe

theorem restore :
    addressWith (@match_reservation) = vmem_write_addr ∧
    writeWith (@match_reservation) = vmem_write ∧
    storeWith (@match_reservation) = execute_STORECON ∧
    executeWith (@match_reservation) = execute := ⟨rfl,rfl,rfl,rfl⟩

end SailBridge.SailAtom
