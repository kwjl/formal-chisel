import CIRCTImmediate
import CIRCTTerms
meta import Lean.Elab.Command
meta import Init

/- Read the checked applications in BoomFullTrace, and propose one common
   valuation of the raw SSA coordinates. A kernel-checked equality at each
   use site checks that the full register projections agree. -/
namespace CIRCTSSA.Private.Route
open BoomFullTrace BoomOutputs

structure Context where
  q : Registers
  u : Valuation
  z : Back
  d : Deep
  extra : Nat → Nat

abbrev choose (i split a b : Nat) := bif Nat.ble split i then b else a
abbrev atKey (extra : Nat → Nat) (i key x : Nat) := bif Nat.beq i key then x else extra i

-- Congruence once per entire application, even for thousands of inputs.
-- Using one conversion per width avoids a proof chain of partially
-- applied bank functions and the corresponding quadratic argument lists.
abbrev Convert := (w : Nat) → BitVec w → BitVec w

theorem transfer {α : Type} (g : Convert → α) :
    g (fun w x => BitVec.ofNat w x.toNat) = g (fun _ x => x) :=
  congrArg g (funext fun _ => funext PrivateBridge.word)

meta section
open Lean Elab Command
open Terms (nat)

def context := mkConst ``Context
def base := mkConst ``Nat
def typ := Level.succ Level.zero
def namespaceOf (hw : Bool) := if hw then `PrivateHW else `PrivateFIRRTL

def fields (c : Expr) := #[``Context.q,``Context.u,``Context.z,``Context.d].map fun x => mkApp (mkConst x) c

-- Take the two actual functions from the dependent arguments of checked.
partial def collect (e : Expr) : CommandElabM (Array (Expr × Expr)) := do
  let xs := e.getAppArgs
  if e.isAppOfArity ``checked 4 then return #[(xs[1]!,xs[2]!)]
  unless e.isAppOfArity ``joinBanks 4 do throwError "unexpected BOOM register tree"
  return (← collect xs[2]!) ++ (← collect xs[3]!)

def instantiate (body : Expr) (args : Array Expr) : Expr := Id.run do
  let mut t := body
  for _ in args do t := t.bindingBody!
  return t.instantiateRev args

def arguments (c : Expr) : CommandElabM (Array (Expr × Expr)) := do
  let xs := fields c
  let mut rows := #[]
  for (name,n) in [(``supplyPair,3),(``advancePair,4)] do
    let body := (← getConstInfo name).value?.get!
    rows := rows ++ (← collect (instantiate body (xs.extract 0 n)))
  for j in [:145] do
    let body := (← getConstInfo (Name.str `BoomFullTrace ("wire" ++ toString j))).value?.get!
    rows := rows ++ (← collect (instantiate body xs))
  unless rows.size == 180 do throwError "incomplete bank tree"
  return rows

def suffix (call : Expr) : String :=
  (call.getAppFn.constName!.getPrefix.toString.drop "BoomReadBank".length).toString

def linked (hw : Bool) (call : Expr) := Name.str (namespaceOf hw) ("linked" ++ suffix call)

def funTy (t : Expr) := mkForall `c .default context t
def lam (e : Expr) := mkLambda `c .default context e

def define (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| Lean.addDecl (forceExpose := true) <| .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

-- Build the dispatch as small balanced pages. The final partial page
-- and any unbound slot return the supplied unrelated state.
partial def tree (a : Array (Nat × Expr)) : Expr :=
  if a.size < 2 then a[0]!.2 else
  let m := a.size / 2
  mkApp4 (mkConst ``choose) (mkBVar 0) (nat a[m]!.1)
    (tree (a.extract 0 m)) (tree (a.extract m a.size))

def coordinates (hw : Bool) : CommandElabM Unit := do
  let ns := namespaceOf hw
  let c := mkBVar 1
  let i := mkBVar 0
  let mut keys : Std.HashMap Nat Expr := {}
  for (left,right) in ← arguments c do
    let call := if hw then left else right
    let info ← getConstInfo (linked hw call)
    let params := info.type.bindingBody!.appArg!.getAppArgs
    let actual := call.getAppArgs
    unless params.size == actual.size do throwError "arity changed"
    for j in [:params.size] do
      let word := params[j]!
      let slot := word.appArg!.appArg!
      let raw := if slot.isAppOfArity ``OfNat.ofNat 3 then slot.getAppArgs[1]! else slot
      let some k := raw.rawNatLit? | throwError "missing slot in {call.getAppFn}"
      unless keys.contains k do
        keys := keys.insert k (mkApp2 (mkConst ``BitVec.toNat) word.appFn!.appArg! actual[j]!)
  let table := keys.toArray.qsort fun a b => a.1 < b.1
  let ty := funTy (mkForall `i .default base base)
  let mut pages := #[]
  let extra := mkApp (mkConst (Name.str ns "initialInputs")) c
  for j in [:((table.size+63)/64)] do
    let part := table.extract (64*j) (64*(j+1))
    let es := part.map fun (n,x) => (n, mkApp4 (mkConst ``atKey) extra i (nat n) x)
    let name := Name.str ns ("sourcePage" ++ toString j)
    define name ty (lam (mkLambda `i .default base (tree es)))
    pages := pages.push (part[0]!.1,mkApp2 (mkConst name) c i)
  define (Name.str ns "sources") ty (lam (mkLambda `i .default base (tree pages)))
  logInfo m!"{ns} has {keys.size} graph inputs"

-- Every use of an input must agree with the common coordinate table.
-- The proof of word equality is checked against the argument obtained
-- from the original BoomFullTrace application, including its offset.
def attach (hw : Bool) (lo hi : Nat) : CommandElabM Unit := do
  let ns := namespaceOf hw
  let c := mkBVar 0
  let source := mkApp (mkConst (Name.str ns "sources")) c
  for (left,right) in (← arguments c).extract lo hi do
    let call := if hw then left else right
    let lemma := linked hw call
    let body := (← getConstInfo lemma).type.bindingBody!
    let mapped := body.appFn!.appArg!.find? (fun e => e.isConstOf ``PrivateMap.view)
    let input := if hw || mapped.isSome then source else mkApp (mkConst ``PrivateMap.view) source
    let eq := body.instantiate1 input
    let actual := eq.appFn!.appArg!
    let rhs := eq.appArg!
    let fn := Name.str ns ("from" ++ suffix call)
    let ty := eq.getAppArgs[0]!
    define fn (funTy ty) (lam actual)
    let xs := rhs.getAppArgs
    let ys := call.getAppArgs
    let mut conv := call.getAppFn
    for j in [:xs.size] do
      let w := xs[j]!.appFn!.appArg!
      conv := mkApp conv (mkApp2 (mkBVar 0) w (ys[j]!.liftLooseBVars 0 1))
    let g := mkLambda `convert .default (mkConst ``Convert) conv
    let h := mkApp2 (mkConst ``transfer) ty g
    let lhs := mkApp (mkConst fn) c
    let val := mkAppN (mkConst ``Eq.trans [typ]) #[ty,lhs,rhs,call,mkApp (mkConst lemma) input,h]
    let goal := mkApp3 (mkConst ``Eq [typ]) ty lhs call
    liftCoreM <| Lean.addDecl <| .thmDecl {
      name := Name.str ns ("bound" ++ suffix call), levelParams := [], type := funTy goal, value := lam val }

-- Preserve the exact join tree (including wire order) of the consumer.
-- The final Eq endpoints are the new product and the old step function.
structure Linked where
  ty : Expr
  lhs : Expr
  rhs : Expr
  proof : Expr

partial def assemble (hw : Bool) (c e : Expr) : CommandElabM Linked := do
  let xs := e.getAppArgs
  if e.isAppOfArity ``joinBanks 4 then
    let l ← assemble hw c xs[2]!
    let r ← assemble hw c xs[3]!
    let args := #[l.ty,r.ty,l.lhs,l.rhs,r.lhs,r.rhs,l.proof,r.proof]
    let mut t := (← getConstInfo ``pairEq).type
    for _ in args do t := t.bindingBody!
    let eq := (t.instantiateRev args).getAppArgs
    return ⟨eq[0]!,eq[1]!,eq[2]!,mkAppN (mkConst ``pairEq) args⟩
  if e.isAppOfArity ``checked 4 then
    let call := if hw then xs[1]! else xs[2]!
    let name := Name.str (namespaceOf hw) ("bound" ++ suffix call)
    let eq := ((← getConstInfo name).type.bindingBody!.instantiate1 c).getAppArgs
    return ⟨eq[0]!,eq[1]!,eq[2]!,mkApp (mkConst name) c⟩
  let some name := e.getAppFn.constName? | throwError "unexpected feed leaf"
  unless name.toString.startsWith "BoomFullTrace.wire" do throwError "unknown wire {name}"
  assemble hw c (instantiate (← getConstInfo name).value?.get! xs)

def compose (hw : Bool) : CommandElabM Unit := do
  let c := mkBVar 0
  let ns := namespaceOf hw
  for (label,name,n) in [("supply",``supplyPair,3),("advance",``advancePair,4),("feed",``feedPair,5)] do
    let args := ((fields c).push (mkApp (mkConst ``Context.u) c)).extract 0 n
    let p ← assemble hw c (instantiate (← getConstInfo name).value?.get! args)
    let fn := Name.str ns label
    define fn (funTy p.ty) (lam p.lhs)
    let rhs := Name.str `BoomFullTrace (label ++ if hw then "HW" else "Ref")
    let goal := mkApp3 (mkConst ``Eq [typ]) p.ty (mkApp (mkConst fn) c) (mkAppN (mkConst rhs) args)
    liftCoreM <| Lean.addDecl <| .thmDecl {
      name := Name.str ns (label ++ "Eq"), levelParams := [], type := funTy goal, value := lam p.proof }

end
end CIRCTSSA.Private.Route
