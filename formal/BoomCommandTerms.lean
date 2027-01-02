import BoomCommandLane
import Lean.Elab.Command
meta import Lean.Elab.Command
meta import Init

/- Build proof-carrying expressions from the very definitions used by
   the source printer. This elaborator is a witness producer. Kernel
   conversion compares the erased result to the full ordered inventory. -/
namespace CIRCTSSA.Command
open Lean
set_option maxRecDepth 60000

meta partial def liftTerm (e : Expr) : CoreM Expr := do
  if let .letE _ _ v body _ := e then return ← liftTerm (body.instantiate1 v)
  if e.isAppOf ``List.nil then return mkApp (mkConst ``List.nil [.zero]) (mkConst ``Term)
  if e.isAppOf ``List.cons then
    return mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Term)
      (← liftTerm e.getAppArgs[1]!) (← liftTerm e.getAppArgs[2]!)
  let some n := e.getAppFn.constName? | return e
  if n.getPrefix != `CIRCTSSA.MemorySource then return e
  if e.isConst then
    let some (.defnInfo info) := (← getEnv).find? n | throwError "missing operand {n}"
    return ← liftTerm info.value
  let .str _ tail := n | throwError "unexpected operand {n}"
  return mkAppN (mkConst (.str `CIRCTSSA.Command tail)) (← e.getAppArgs.mapM liftTerm)

elab "operand% " id:ident : term => do
  liftTerm (mkConst (`CIRCTSSA.MemorySource ++ id.getId))

end CIRCTSSA.Command
