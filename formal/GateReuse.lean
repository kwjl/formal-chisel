import GateSupport
meta import Lean.Elab.Tactic.Basic

namespace GateProof
meta section
open Lean Meta Elab Tactic

-- Match a previously proved abstract lane directly on the next outputs.
-- Only cut atoms may change, and every occurrence must receive the same term.
abbrev Bindings := Std.HashMap Expr Expr
partial def matchLane (pat goal : Expr) : StateT Bindings Option Unit := do
  if let some prev := (← get)[pat]? then
    guard (prev == goal)
    return
  if !pat.isFVar then
    guard (pat.getAppFn == goal.getAppFn)
    if isBinary pat then
      matchLane pat.appFn!.appArg! goal.appFn!.appArg!
      matchLane pat.appArg! goal.appArg!
    else if pat.isAppOf ``cond then
      matchLane pat.appFn!.appFn!.appArg! goal.appFn!.appFn!.appArg!
      matchLane pat.appFn!.appArg! goal.appFn!.appArg!
      matchLane pat.appArg! goal.appArg!
    else guard (pat == goal)
  modify (·.insert pat goal)

structure AbstractLane where
  key : Expr
  params : Array Expr
  proof : Expr

abbrev LaneCache := StateT (List AbstractLane) Lanes
partial def reuseLanes (goal : Expr) : LaneCache Expr := do
  if goal.isAppOf ``Bool.and then
    let x := goal.appFn!.appArg!
    let y := goal.appArg!
    return mkApp4 (mkConst ``both) x y (← reuseLanes x) (← reuseLanes y)
  for l in (← get) do
    if let some (_,u) := (matchLane l.key goal).run {} then
      return mkAppN l.proof (l.params.map fun p => u[p]!)
  let cut ← findSupport goal
  let (v,s) := (pattern goal cut 0).run {}
  let some pf ← lane v s | throwError "could not replay gate support"
  modify fun cache => ⟨v,s.params,pf⟩ :: cache.take 64
  return mkAppN pf s.args

elab "gate_reuse" : tactic => withMainContext do
  let some (ty,x,y) := (← getMainTarget).eq? | throwError "expected equality"
  unless ty.isAppOf ``BitVec do throwError "expected BitVec equality"
  let w ← n ty.appArg!
  let ((a,p),_) ← (normalizeWith true true (cmp w x y)).run {}
  let (_,g) ← (numberWires a).run {}
  let cuts ← plan g
  let ((b,q),s) ← (sweep g cuts a).run {}
  let ((pf,_),_) ← ((reuseLanes b).run []).run s.lemmas
  let eq := combine (cmp w x y) a b p q
  (← getMainGoal).assign (mkApp6 (mkConst ``done) (mkRawNatLit w) x y b eq pf)
  replaceMainGoal []
end
end GateProof
