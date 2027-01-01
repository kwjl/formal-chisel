import GateSweep
meta import Lean.Elab.Tactic.Basic

/-!
Compute a small set of gates sufficient for each remaining output bit.
The first solver call is a search heuristic only. Independently refuting the
abstracted circuit in Lean proves the lane for *all* values of its cut wires.
This makes one proof reusable across register rows and address bits.
-/
namespace GateProof
meta section
open Lean Meta Elab Tactic

-- Every clause emitted by visit has its own gate as the first literal.
-- Trace the empty clause back to those input clauses. An imprecise hint
-- can only change the size of the abstraction or make the second proof fail.
def supportCut (g : Graph) (cert : String) : MetaM ExprSet := do
  let (inputs,_) ← traceSupport g cert
  let mut required : ExprSet := {}
  for i in inputs do
    let var := g.clauses[i-1]!.lits[0]!.natAbs
    required := required.insert g.vars[var]!
  let mut cut : ExprSet := {}
  for e in g.vars do
    if !required.contains e then cut := cut.insert e
  return cut

def findSupport (goal : Expr) : MetaM ExprSet := do
  let (idx,g) ← (visit goal).run {}
  let g := {g with clauses := g.clauses.push ⟨#[-idx], goal⟩}
  let some cert ← solve? g #["--sat"] | throwError "unproved gate miter"
  supportCut g cert

partial def supportedLanes (goal : Expr) : Lanes Expr := do
  if goal.isAppOf ``Bool.and then
    let x := goal.appFn!.appArg!
    let y := goal.appArg!
    return mkApp4 (mkConst ``both) x y (← supportedLanes x) (← supportedLanes y)
  let cut ← findSupport goal
  let (v,s) := (pattern goal cut 0).run {}
  let some pf ← lane v s | throwError "could not replay gate support"
  return mkAppN pf s.args

elab "gate_support" : tactic => withMainContext do
  let some (ty,x,y) := (← getMainTarget).eq? | throwError "expected equality"
  unless ty.isAppOf ``BitVec do throwError "expected BitVec equality"
  let w ← n ty.appArg!
  let ((a,p),_) ← (normalizeWith true true (cmp w x y)).run {}
  let (_,g) ← (numberWires a).run {}
  let cuts ← plan g
  let ((b,q),s) ← (sweep g cuts a).run {}
  let (pf,_) ← (supportedLanes b).run s.lemmas
  let eq := combine (cmp w x y) a b p q
  (← getMainGoal).assign (mkApp6 (mkConst ``done) (mkRawNatLit w) x y b eq pf)
  replaceMainGoal []
end
end GateProof
