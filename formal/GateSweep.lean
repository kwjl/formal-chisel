import GateProof
meta import Lean.Elab.Tactic.Basic
meta import Lean.Meta.Closure

namespace GateProof

theorem byGate (x y : Bool) (p : (((x ^^ y) ^^ true) = true → False) → False) : x = y := by
  cases x <;> cases y <;> simp_all

theorem swapAnd (x y : Bool) : (x && y) = (y && x) := Bool.and_comm ..
theorem swapOr (x y : Bool) : (x || y) = (y || x) := Bool.or_comm ..
theorem swapXor (x y : Bool) : (x ^^ y) = (y ^^ x) := Bool.xor_comm ..

-- Table i b t says row i of the truth table t contains Boolean b.
-- The index is symbolic. Table entries are ordinary Nat expressions and
-- kernel definitional equality checks every bit-parallel gate operation.
structure Table (i : Nat) (b : Bool) (t : Nat) : Prop where
  bit : t.testBit i = b

def chooseRow (n i : Nat) (b : Bool) := bif b then n+i else i
def ones (n : Nat) := (1 <<< n) - 1
theorem ones_eq (n : Nat) : ones n = 2^n - 1 := by simp [ones, Nat.shiftLeft_eq]

theorem firstRow : (0 : Nat) < 1 := by decide
theorem nextRow (n i : Nat) (b : Bool) (h : i < n) : chooseRow n i b < n+n := by
  cases b <;> simp [chooseRow] <;> omega
theorem column (n i : Nat) (b : Bool) (h : i < n) :
    Table (chooseRow n i b) b (ones n <<< n) := by
  constructor
  cases b <;> simp [chooseRow, Nat.testBit_shiftLeft, ones_eq, h, Nat.not_le_of_lt h]
theorem extend (n i : Nat) (b x : Bool) (t : Nat) (h : i < n) (prev : Table i x t) :
    Table (chooseRow n i b) x ((t &&& ones n) ||| (t <<< n)) := by
  constructor
  cases b <;> simp [chooseRow, Nat.testBit_shiftLeft, ones_eq, h, Nat.not_le_of_lt h, prev.bit, show ¬n + i < n by omega]
theorem low (i : Nat) : Table i false 0 := ⟨by simp⟩
theorem high (n i : Nat) (h : i < n) : Table i true (ones n) := ⟨by simp [ones,Nat.shiftLeft_eq,h]⟩
theorem tableAnd (i : Nat) (x y : Bool) (a b : Nat) (l : Table i x a) (r : Table i y b) :
    Table i (x && y) (a &&& b) := ⟨by rw [Nat.testBit_and,l.bit,r.bit]⟩
theorem tableOr (i : Nat) (x y : Bool) (a b : Nat) (l : Table i x a) (r : Table i y b) :
    Table i (x || y) (a ||| b) := ⟨by rw [Nat.testBit_or,l.bit,r.bit]⟩
theorem tableXor (i : Nat) (x y : Bool) (a b : Nat) (l : Table i x a) (r : Table i y b) :
    Table i (x ^^ y) (a ^^^ b) := ⟨by rw [Nat.testBit_xor,l.bit,r.bit]⟩
theorem tableMux (i : Nat) (c x y : Bool) (a b d : Nat)
    (k : Table i c a) (l : Table i x b) (r : Table i y d) :
    Table i (bif c then x else y) (d ^^^ (a &&& (b ^^^ d))) := by
  constructor
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, k.bit,l.bit,r.bit]
  cases c <;> cases x <;> cases y <;> rfl
theorem finish (n i : Nat) (x : Bool) (h : i < n) (t : Table i x (ones n)) :
    (x = true → False) → False :=
  fun f => f (t.bit.symm.trans (high n i h).bit)

meta section
open Lean Meta Elab Tactic

-- The search process provides candidate cut points only. No executable
-- check performed by that process becomes part of the theorem.
abbrev Cuts := Std.HashMap Nat (Nat × Array Nat)

-- The planner needs wire indices, not CNF clauses or clause proofs.
-- Keep the same preorder as visit, with the root numbered 1.
partial def numberWires (e : Expr) : M Unit := do
  let e := e.consumeMData
  if (← get).idx.contains e then return
  discard <| register e
  if isBinary e then
    numberWires e.appFn!.appArg!
    numberWires e.appArg!
  else if e.isAppOf ``cond then
    numberWires e.appFn!.appFn!.appArg!
    numberWires e.appFn!.appArg!
    numberWires e.appArg!

def plan (g : Graph) : MetaM Cuts := do
  let output ← IO.FS.withTempFile fun input path => do
    let mut text := ""
    for v in g.vars do
      let k := v.getAppFn.constName?.getD `unknown
      let a := v.getAppArgs
      let id (t : Expr) := toString g.idx[t.consumeMData]!
      if isBinary v then text := text ++ s!"{k} {id a[0]!} {id a[1]!}\n"
      else if k == ``cond then text := text ++ s!"m {id a[1]!} {id a[2]!} {id a[3]!}\n"
      else if v == bool true then text := text ++ "Bool.true\n"
      else if v == bool false then text := text ++ "Bool.false\n"
      else text := text ++ "b\n"
    input.putStr text
    input.flush
    IO.Process.output {cmd := ".tools/cold/gatecuts",args := #[path.toString]}
  unless output.exitCode == 0 do throwError "cut planning failed: {output.stderr}"
  let mut cuts := {}
  for line in output.stdout.splitOn "\n" do
    if line.isEmpty then continue
    let some (i :: y :: rest) := (line.splitOn " ").mapM String.toNat? | throwError "invalid cut"
    if i == 0 || i >= g.vars.size || y > g.vars.size || rest.any (· > g.vars.size) then
      throwError "out of bounds cut"
    cuts := (cuts : Cuts).insert i (y,rest.toArray)
  return cuts

structure Sweep where
  memo : Std.HashMap Expr (Expr × Expr) := {}
  lemmas : Std.HashMap Expr (Option Expr) := {}

abbrev S := StateT Sweep MetaM

abbrev Tables := Std.HashMap Expr (Nat × Expr)

partial def evaluate (i e : Expr) : StateT Tables MetaM (Nat × Expr) := do
  if let some t := (← get)[e]? then return t
  let v := e.getAppArgs
  let num := mkRawNatLit
  let t ← if isBinary e then do
      let (a,l) ← evaluate i v[0]!
      let (b,r) ← evaluate i v[1]!
      let (op,th) := if e.isAppOf ``Bool.and then (Nat.land,``tableAnd)
        else if e.isAppOf ``Bool.or then (Nat.lor,``tableOr) else (Nat.xor,``tableXor)
      pure (op a b, mkApp7 (mkConst th) i v[0]! v[1]! (num a) (num b) l r)
    else if e.isAppOf ``cond then do
      let (a,k) ← evaluate i v[1]!
      let (b,l) ← evaluate i v[2]!
      let (d,r) ← evaluate i v[3]!
      pure (d ^^^ (a &&& (b ^^^ d)), mkAppN (mkConst ``tableMux)
        #[i,v[1]!,v[2]!,v[3]!,num a,num b,num d,k,l,r])
    else throwError "unbound wire in cut"
  modify (·.insert e t)
  return t

def byTable (goal : Expr) (params : Array Expr) : MetaM Expr := do
  let num := mkRawNatLit
  let mut i := num 0
  let mut h := mkConst ``firstRow
  let mut n := 1
  let mut inputs : Array (Expr × Nat × Expr) := #[]
  for x in params do
    let mut extended := #[]
    for (y,t,pf) in inputs do
      extended := extended.push (y,t ||| (t <<< n),
        mkApp7 (mkConst ``extend) (num n) i x y (num t) h pf)
    inputs := extended.push (x, (((1 <<< n) - 1) <<< n), mkApp4 (mkConst ``column) (num n) i x h)
    h := mkApp4 (mkConst ``nextRow) (num n) i x h
    i := mkApp3 (mkConst ``chooseRow) (num n) i x
    n := n+n
  let mut ts : Tables := {}
  for (x,t,p) in inputs do ts := ts.insert x (t,p)
  ts := ts.insert (bool true) (((1 <<< n) - 1),mkApp3 (mkConst ``high) (num n) i h)
  ts := ts.insert (bool false) (0,mkApp (mkConst ``low) i)
  let ((result,proof),_) ← (evaluate i goal).run ts
  unless result == ((1 <<< n) - 1) do throwError "inequivalent gate cut"
  let hyp := mkForall `h .default (assumeType goal (-1)) (mkConst ``False)
  let mut ty := (mkForall `h .default hyp (mkConst ``False)).abstract params
  let mut pf := (mkApp5 (mkConst ``finish) (num n) i goal h proof).abstract params
  for _ in params do
    ty := mkForall `x .default (mkConst ``Bool) ty
    pf := mkLambda `x .default (mkConst ``Bool) pf
  mkAuxTheorem ty pf

def localProof (x y : Expr) (inputs : ExprSet) : S Expr := do
  if x == y then return yes x
  if isBinary x then
    let k := x.getAppFn.constName!
    let a := x.appFn!.appArg!
    let b := x.appArg!
    if let some (v,h) := simple k a b then
      if v == y then return h
    if mkApp2 x.getAppFn b a == y then
      let t := if k == ``Bool.or then ``swapOr else if k == ``Bool.and then ``swapAnd else ``swapXor
      return mkApp2 (mkConst t) a b
  let goal := gateXor (gateXor x y) (bool true)
  let (v,s) := (pattern goal inputs 0).run {}
  if s.params.size <= 15 then
    let pf ← match (← get).lemmas[v]? with
      | some (some p) => pure p
      | _ => do
        let p ← byTable v s.params
        modify fun st => { st with lemmas := st.lemmas.insert v (some p) }
        pure p
    return mkApp3 (mkConst ``byGate) x y (mkAppN pf s.args)
  let (lemma?,dict) ← (lane v s).run (← get).lemmas
  modify (fun z => {z with lemmas := dict})
  let some pf := lemma? | throwError "could not prove suggested gate equality"
  return mkApp3 (mkConst ``byGate) x y (mkAppN pf s.args)

partial def sweep (g : Graph) (cuts : Cuts) (e : Expr) : S (Expr × Expr) := do
  let e := e.consumeMData
  if let some prev := (← get).memo[e]? then return prev
  let mut z := e
  let mut p := yes e
  let a := e.getAppArgs
  if isBinary e then
    let (x,l) ← sweep g cuts a[0]!
    let (y,r) ← sweep g cuts a[1]!
    z := mkApp2 e.getAppFn x y
    if e != z then p := mkApp7 (mkConst ``binary) e.getAppFn a[0]! a[1]! x y l r
  else if e.isAppOf ``cond then
    let (c,i) ← sweep g cuts a[1]!
    let (x,l) ← sweep g cuts a[2]!
    let (y,r) ← sweep g cuts a[3]!
    z := muxB c x y
    if z != e then p := mkAppN (mkConst ``branch) #[a[1]!,a[2]!,a[3]!,c,x,y,i,l,r]
  else
    return (e,p)
  if let some (j,front) := cuts[g.idx[e]!]? then
    let wires := (← get).memo
    let read (i : Nat) :=
      if i == g.vars.size then bool true else
      let q := g.vars[i]!
      (wires[q]?.map Prod.fst).getD q
    let target := read j
    if z != target then
      let mut inputs : ExprSet := {}
      for f in front do inputs := inputs.insert (if f == g.idx[e]! then z else read f)
      let h ← localProof z target inputs
      p := combine e z target p h
      z := target
  modify fun s => {s with memo := s.memo.insert e (z,p)}
  return (z,p)

def proveSweep (joint indexedReads : Bool) : TacticM Unit := withMainContext do
  let some (ty,x,y) := (← getMainTarget).eq? | throwError "expected equality"
  unless ty.isAppOf ``BitVec do throwError "expected BitVec equality"
  let w ← n ty.appArg!
  let ((a,p),_) ← (normalizeWith true indexedReads (cmp w x y)).run {}
  let (_,g) ← (numberWires a).run {}
  let cuts ← plan g
  let ((b,q),s) ← (sweep g cuts a).run {}
  -- Several arithmetic cones share most of their carry logic across
  -- outputs. In that case replay one refutation of the entire residual.
  let pf ← if joint then do
      let (v,pat) := (pattern b {} 0).run {}
      let (some h,_) ← (lane v pat #["--sat"]).run s.lemmas
        | throwError "unproved joint gate equality"
      pure (mkAppN h pat.args)
    else do
      let (pf,_) ← (lanes b).run s.lemmas
      pure pf
  let eq := combine (cmp w x y) a b p q
  (← getMainGoal).assign (mkApp6 (mkConst ``done) (mkRawNatLit w) x y b eq pf)
  replaceMainGoal []

elab "gate_sweep" : tactic => proveSweep false false
elab "gate_index" : tactic => proveSweep false true
elab "gate_joint" : tactic => proveSweep true false
end
end GateProof
