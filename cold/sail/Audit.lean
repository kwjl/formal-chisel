import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Traverse the checked kernel declarations once for a group of results.
This uses the same dependency traversal as Lean's print-axioms command.
Each theorem is still checked separately in its own module. -/
namespace SailAudit
open Lean Elab Command

def check (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  if roots.isEmpty then throwError "empty axiom audit"
  for name in roots do
    unless (env.checked.get.find? name).isSome do
      throwError "missing audit declaration {name}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  if state.axioms.contains ``sorryAx then throwError "proof depends on sorryAx"
  logInfo m!"Axioms for {roots.size} declarations {roots}\n{state.axioms}"

end SailAudit
