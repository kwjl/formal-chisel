import GateSweep
meta import Lean.Elab.Tactic.Basic

namespace GateProof
open BitVec

-- Multiplication modulo 2^w depends only on the low w bits of both
-- operands, even if the two multipliers chose different output widths.
theorem productPrefix (w m n : Nat) (a b : BitVec m) (c d : BitVec n)
    (hm : w ≤ m) (hn : w ≤ n)
    (u : a.setWidth w = c.setWidth w) (v : b.setWidth w = d.setWidth w)
    (i : Nat) (hi : i < w) :
    (a * b).getLsbD i = (c * d).getLsbD i := by
  have h : (a * b).setWidth w = (c * d).setWidth w := by
    rw [setWidth_mul a b hm, setWidth_mul c d hn, u, v]
  have eq := congrArg (fun x => x.getLsbD i) h
  simpa only [getLsbD_setWidth, hi, decide_true, Bool.true_and] using eq

meta section
open Lean Meta Elab Tactic

-- Try to match products without blasting the quadratic multiplier array.
-- An unproved operand match leaves the two product bits independent.
def productMatch (m n : Nat) (x y : Expr) : MetaM (Option Expr) := do
  let w := min m n
  let a := x.getAppArgs[4]!
  let b := x.getAppArgs[5]!
  let c := y.getAppArgs[4]!
  let d := y.getAppArgs[5]!
  let num := mkRawNatLit
  let resize (k : Nat) (z : Expr) := mkApp3 (mkConst ``BitVec.setWidth) (num k) (num w) z
  let sameInput (l r : Expr) := do
    let prop ← mkEq (resize m l) (resize n r)
    check prop true true
  try
    let u ← sameInput a c
    let v ← sameInput b d
    let le (k : Nat) := do mkDecideProof (← mkAppM ``LE.le #[num w, num k])
    return some (mkAppN (mkConst ``productPrefix)
      #[num w, num m, num n, a, b, c, d, ← le m, ← le n, u, v])
  catch _ => return none

def products (g : Graph) : MetaM Sweep := do
  let mut byProduct : Std.HashMap Expr (Array (Nat × Expr)) := {}
  for e in g.vars do
    if !e.isAppOf ``BitVec.getLsbD then continue
    let x := e.getAppArgs[1]!
    if !x.isAppOf ``HMul.hMul then continue
    byProduct := byProduct.insert x ((byProduct.getD x #[]).push (← n e.appArg!, e))
  let mut s : Sweep := {}
  let mut reps : Array (Nat × Expr) := #[]
  for (x,bits) in byProduct do
    let m ← n x.getAppArgs[0]!.appArg!
    let mut found := false
    for (k,y) in reps do
      if bits.any (fun (i,_) => i >= k) then continue
      let some p ← productMatch m k x y | continue
      let mut wires := s.memo
      for (i,e) in bits do
        let h ← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit i,mkRawNatLit (min m k)])
        wires := wires.insert e (getBit k y i, mkApp2 p (mkRawNatLit i) h)
      s := {s with memo := wires}
      found := true
      break
    if !found then reps := reps.push (m,x)
  return s

elab "gate_mul" : tactic => withMainContext do
  let some (ty,x,y) := (← getMainTarget).eq? | throwError "expected equality"
  unless ty.isAppOf ``BitVec do throwError "expected BitVec equality"
  let w ← n ty.appArg!
  let ((a,p),_) ← (normalize true (cmp w x y)).run {}
  let (_,orig) ← (numberWires a).run {}
  let initial ← products orig
  let ((d,r),_) ← (sweep orig {} a).run initial
  let (_,g) ← (numberWires d).run {}
  let cuts ← plan g
  let ((b,q),s) ← (sweep g cuts d).run {}
  let (pf,_) ← (lanes b).run s.lemmas
  let eq := combine (cmp w x y) a b p (combine a d b r q)
  (← getMainGoal).assign (mkApp6 (mkConst ``done) (mkRawNatLit w) x y b eq pf)
  replaceMainGoal []
end
end GateProof
