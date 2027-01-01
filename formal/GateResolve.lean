import GateMul
meta import Lean.Elab.Tactic.Basic

/-! Resolution on bitsets. Each bit represents one wire in the actual
normalized circuit. A clause holds when falsifying all its positive and
negative literals implies the remaining proposition. Only the search for
pivots is external to the Lean proof. -/
namespace GateProof.Resolution

abbrev Row := Nat → Bool
def fork (l r : Row) (i : Nat) : Bool := bif i % 2 == 0 then l (i/2) else r (i/2)
def leaf (x : Bool) : Row := fun _ => x

-- Carry the wire identity through the binary routing table. Checking
-- a lookup should never unfold the Boolean circuit it selects.
structure At (r : Row) (i : Nat) (x : Bool) : Prop where
  eq : r i = x
theorem here (x : Bool) : At (leaf x) 0 x := ⟨rfl⟩
theorem lo (l r : Row) (i : Nat) (x : Bool) (h : At l i x) :
    At (fork l r) (i*2) x := by
  constructor
  simp [fork, h.eq]
theorem hi (l r : Row) (i : Nat) (x : Bool) (h : At r i x) :
    At (fork l r) (i*2+1) x := by
  constructor
  simp [fork,show (i*2+1)%2=1 by omega,show (i*2+1)/2=i by omega,h.eq]

def mask (i : Nat) : Nat := 1 <<< i
def extend (s i : Nat) := s ||| mask i
def merge (s i t : Nat) := (s ^^^ mask i) ||| t

def SetTo (r : Row) (s : Nat) (b : Bool) : Prop :=
  ∀ i, s.testBit i = true → r i = b

structure Holds (r : Row) (p n : Nat) (A : Prop) : Prop where
  run : SetTo r p false → SetTo r n true → A

theorem start (r : Row) (A : Prop) (h : A) : Holds r 0 0 A :=
  ⟨fun _ _ => h⟩

theorem split (r : Row) (s i : Nat) (b : Bool) (h : SetTo r (extend s i) b) :
    SetTo r s b ∧ r i = b := by
  constructor
  · exact fun j e => h j (by simp [extend, Nat.testBit_or, e])
  · exact h i (by simp [extend, mask, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow])

theorem pos (r : Row) (p n i : Nat) (x : Bool) (e : At r i x) (A : Prop) (h : Holds r p n (x = false → A)) :
    Holds r (extend p i) n A :=
  ⟨fun x y => h.run (split r p i false x).1 y (e.eq.symm.trans (split r p i false x).2)⟩

theorem neg (r : Row) (p n i : Nat) (x : Bool) (e : At r i x) (A : Prop) (h : Holds r p n (x = true → A)) :
    Holds r p (extend n i) A :=
  ⟨fun x y => h.run x (split r n i true y).1 (e.eq.symm.trans (split r n i true y).2)⟩

-- Toggling an absent pivot only weakens the result. This also allows
-- the search to use strict subclauses of the requested LRAT hints.
theorem left (r : Row) (s i t : Nat) (b : Bool)
    (h : SetTo r (merge s i t) b) (hi : r i = b) : SetTo r s b := by
  intro j hj
  by_cases he : i = j
  · exact he ▸ hi
  · exact h j (by simp [merge, mask, Nat.shiftLeft_eq, Nat.testBit_two_pow,
      Nat.testBit_or, Nat.testBit_xor, he, hj])

theorem right (r : Row) (s i t : Nat) (b : Bool)
    (h : SetTo r (merge s i t) b) : SetTo r t b :=
  fun j hj => h j (by simp [merge, Nat.testBit_or, hj])

theorem resolve (r : Row) (p n a b i : Nat) (h : Holds r p n False) (k : Holds r a b False) :
    Holds r (merge p i a) (merge b i n) False := by
  constructor
  intro x y
  cases hi : r i
  · exact h.run (left r p i a false x hi) (right r b i n true y)
  · exact k.run (right r p i a false x) (left r b i n true y hi)

theorem finish (r : Row) (h : Holds r 0 0 False) : False :=
  h.run (by simp [SetTo]) (by simp [SetTo])

meta section
open Lean Meta Elab Tactic

-- A balanced table of actual Boolean expressions. At each use of pos
-- and neg the kernel checks the wire index by definitional equality.
partial def row (vs : Array Expr) (i step : Nat) : Expr :=
  if i + step ≥ vs.size then mkApp (mkConst ``leaf) vs[i]!
  else mkApp2 (mkConst ``fork) (row vs i (step*2)) (row vs (i+step) (step*2))

partial def lookup (r : Expr) (i : Nat) (x : Expr) : Expr :=
  if r.isAppOf ``leaf then mkApp (mkConst ``here) x
  else
    let a := r.appFn!.appArg!
    let b := r.appArg!
    let even := i%2 == 0
    mkApp5 (mkConst (if even then ``lo else ``hi)) a b (mkRawNatLit (i/2)) x
      (lookup (if even then a else b) (i/2) x)

-- Keep the masks symbolic until finish. Evaluating a fresh concrete
-- mask at each LRAT step forces thousands of large intermediate Nat
-- comparisons. The kernel instead checks syntactically matching indices
-- at each edge, reducing the two shared arithmetic DAGs only at the root.
-- The tactic still tracks the concrete masks to prune absent pivots.
structure Bits where
  p : Nat
  n : Nat
  pf : Expr
  pm : Expr
  nm : Expr
  deriving Inhabited

def initial (g : Graph) (r : Expr) (indices : Array Nat) (lookups : Array Expr) (c : Clause) : Bits := Id.run do
  let num := mkRawNatLit
  let mut ts := #[mkConst ``False]
  for l in c.lits.reverse do
    ts := ts.push (mkForall `h .default (assumeType g.vars[l.natAbs]! l) ts.back!)
  let mut proof := mkApp3 (mkConst ``start) r ts.back! c.pf
  let mut pm := num 0
  let mut nm := num 0
  let mut p := 0
  let mut n := 0
  for l in c.lits do
    ts := ts.pop
    let i := indices[l.natAbs]!
    let k := if l > 0 then ``pos else ``neg
    let x := g.vars[l.natAbs]!
    proof := mkAppN (mkConst k) #[r,pm,nm,num i,x,lookups[i]!,ts.back!,proof]
    if l > 0 then
      p := p ||| (1 <<< i)
      pm := mkApp2 (mkConst ``extend) pm (num i)
    else
      n := n ||| (1 <<< i)
      nm := mkApp2 (mkConst ``extend) nm (num i)
  return ⟨p,n,proof,pm,nm⟩

def combineBits (r : Expr) (a b : Bits) (i : Nat) : Bits := Id.run do
  if !a.p.testBit i then return a
  if !b.n.testBit i then return b
  let num := mkRawNatLit
  let p := (a.p ^^^ (1 <<< i)) ||| b.p
  let n := (b.n ^^^ (1 <<< i)) ||| a.n
  let pf := mkAppN (mkConst ``resolve) #[r,a.pm,a.nm,b.pm,b.nm,num i,a.pf,b.pf]
  return ⟨p,n,pf,mkApp3 (mkConst ``merge) a.pm (num i) b.pm,
    mkApp3 (mkConst ``merge) b.nm (num i) a.nm⟩

abbrev DB := Std.HashMap Nat (Array Int × Bits)

def resolveHints (r : Expr) (indices : Array Nat) (db : DB) (ls : Array Int) (hints : Array Nat) : MetaM Bits := do
  let mut facts : Std.HashSet Int := {}
  for l in ls do facts := facts.insert (-l)
  let mut steps := #[]
  for id in hints do
    let some (lits,c) := db[id]? | throwError "missing resolution clause"
    let mut pivot : Int := 0
    let mut skip := false
    for l in lits do
      if facts.contains l then
        skip := true
        break
      if !facts.contains (-l) then
        if pivot != 0 && pivot != l then throwError "non-unit resolution hint"
        pivot := l
    if skip then continue
    if pivot == 0 then
      let mut z := c
      for (d,b) in steps.reverse do
        if d > 0 then z := combineBits r b z indices[d.natAbs]!
        else z := combineBits r z b indices[d.natAbs]!
      return z
    steps := steps.push (pivot,c)
    facts := facts.insert pivot
  throwError "no resolution conflict"

def reconstruct (g : Graph) (cert : String) : MetaM Expr := do
  let (inputs,trace) ← traceSupport g cert
  -- Number just the wires occurring in active input clauses. Place the
  -- ones nearest the conflict first. Each mask then scales with the
  -- support of the refutation rather than the largest original gate ID.
  -- Slot zero stays unused, so pivots absent from the support cannot
  -- accidentally select a real gate. The kernel checks every lookup.
  let mut indices := Array.replicate g.vars.size 0
  let mut wires := #[bool false]
  for i in inputs do
    for l in g.clauses[i-1]!.lits do
      let j := l.natAbs
      if indices[j]! == 0 then
        indices := indices.set! j wires.size
        wires := wires.push g.vars[j]!
  let r := row wires 0 1
  let lookups := wires.mapIdx fun i x => lookup r i x
  let mut db : DB := {}
  for i in inputs do
    let c := g.clauses[i-1]!
    db := db.insert i (c.lits,initial g r indices lookups c)
  for (id,ls,hs) in trace do
    let b ← resolveHints r indices db ls hs
    if ls.isEmpty then
      unless b.p == 0 && b.n == 0 do throwError "nonempty resolution result"
      return mkApp2 (mkConst ``finish) r b.pf
    db := db.insert id (ls,b)
  throwError "no final clause"

def refute (goal : Expr) (options : Array String) : MetaM Expr := do
  let (v,g) ← (visit goal).run {}
  let h := mkFVar (← mkFreshFVarId)
  let g := {g with clauses := g.clauses.push ⟨#[-v], h⟩}
  let some cert ← solve? g options | throwError "residual equality not established"
  let proof ← reconstruct g cert
  let hyp := mkForall `h .default (assumeType goal (-v)) (mkConst ``False)
  return mkLambda `h .default hyp (proof.abstract #[h])

elab "gate_resolve" : tactic => withMainContext do
  let some (ty,x,y) := (← getMainTarget).eq? | throwError "expected equality"
  unless ty.isAppOf ``BitVec do throwError "expected BitVec equality"
  let w ← n ty.appArg!
  let ((a,p),_) ← (normalizeWith true true (cmp w x y)).run {}
  let (_,orig) ← (numberWires a).run {}
  let state ← products orig
  let ((d,t),_) ← (sweep orig {} a).run state
  let (_,g) ← (numberWires d).run {}
  let cuts ← plan g
  let ((b,q),_) ← (sweep g cuts d).run {}
  let pf ← refute b #["--sat"]
  let eq := combine (cmp w x y) a b p (combine a d b t q)
  (← getMainGoal).assign (mkApp6 (mkConst ``done) (mkRawNatLit w) x y b eq pf)
  replaceMainGoal []
end
end GateProof.Resolution
