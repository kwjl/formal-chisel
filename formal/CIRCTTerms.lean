import CIRCTMap
meta import Init
meta import Lean.Elab.Command
import Lean.Elab.Command

/- Assemble shared expression DAGs directly. The elaborator only proposes
   applications of the public lemmas. The kernel checks the entire application
   against a statement naming the original bank and the graph slots. -/
namespace CIRCTSSA.Private.Terms
meta section
open Lean Elab Command

structure Term where
  width : Nat
  value : Expr
  proof : Expr
  flag : Bool := false
  deriving Inhabited

def nat := mkRawNatLit
def yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
def reNat (n : Nat) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (nat n)

def rule (d f : Expr) (name : String) (args : Array Expr) (width : Nat)
    (flag := false) (node := true) (ending : Array Expr := #[]) : CommandElabM Term := do
  let n := Name.str `CIRCTSSA.Private.Logic name
  let t := (← getConstInfo n).type
  let mut xs := #[d,f] ++ args
  let mut body := t
  for _ in [:xs.size] do body := body.bindingBody!
  if node then
    xs := xs.push yes
    body := body.bindingBody!
    let eq := body.bindingDomain!.instantiateRev xs
    xs := xs.push (mkApp2 (mkConst ``Eq.refl [.succ .zero]) eq.getAppArgs[0]! eq.appArg!)
    body := body.bindingBody!
  for x in ending do
    xs := xs.push x
    body := body.bindingBody!
  let v := body.appArg!.instantiateRev xs
  return ⟨width, v, mkAppN (mkConst n) xs, flag⟩

def asBool (d f : Expr) (i : Nat) (x : Term) : CommandElabM Term := do
  if x.flag then return x
  rule d f "flag" #[nat i, x.value, x.proof] 1 true false

def getTerm (t : Array Term) (i : Nat) : CommandElabM Term :=
  match t[i]? with
  | some x => pure x
  | none => throwError "missing operand {i}"

-- Each record is (wire, tag, width, a, b, c). The table is topological.
def derive (d f prev : Expr) (ops : Array Nat) : CommandElabM (Array Term) := do
  let empty : Term := ⟨0, d, d, false⟩
  let mut ts := #[]
  for pos in [:ops.size/6] do
    let j := pos*6
    let i := ops[j]!
    let k := ops[j+1]!
    let w := ops[j+2]!
    let a := ops[j+3]!
    let b := ops[j+4]!
    let c := ops[j+5]!
    while ts.size ≤ i do ts := ts.push empty
    let arg := #[nat i]
    if k == 33 then
      let n := Name.str `PrivateMap ("input" ++ toString a)
      let args := #[d,prev,yes,reNat w]
      let mut body := (← getConstInfo n).type
      for _ in args do body := body.bindingBody!
      ts := ts.set! i ⟨w,body.appArg!.instantiateRev args,mkAppN (mkConst n) args,false⟩
    else if k == 32 then
      ts := ts.set! i (← rule d f "input" (arg.push (nat w) ++ #[yes, reNat w]) w false false)
    else if k == 0 then
      if w == 1 then
        ts := ts.set! i (← rule d f "constant" (arg.push (mkConst (if a == 0 then ``false else ``true))) 1 true)
      else
        ts := ts.set! i (← rule d f "literal" (arg ++ #[nat w, nat a]) w false true #[yes])
    else
      let arg := arg.push (nat a)
      let x := ts[a]!
      if k == 12 || k == 23 then
        let dims := if k == 23 then #[nat w] else if w == 1 then #[nat x.width,nat b] else #[nat x.width,nat b,nat w]
        let name := if k == 23 then "castWord" else if w == 1 then "bExt" else "wExt"
        ts := ts.set! i (← rule d f name (arg ++ dims ++ #[x.value,x.proof]) w (k == 12 && w == 1))
      else if k == 20 then
        ts := ts.set! i (← rule d f "parity6" (arg ++ #[nat x.width,x.value,x.proof]) 1 true true #[reNat x.width,reNat 5])
      else if k == 13 then
        ts := ts.set! i (← rule d f "repeatWord" (arg ++ #[nat x.width,nat (w / x.width),x.value,x.proof]) w false true #[yes])
      else if k == 21 then
        let y := ts[b]!
        let rows := x.width / w
        let guarded := rows != 2^y.width
        let small := y.width ≤ 3 && !guarded
        let pad := y.width + (if w == 1 then 0 else (w-1).log2 + 1)
        let name := if small then "small" ++ toString y.width else if guarded then "guarded" else "lookup"
        let dims := if small then #[nat w] else
          #[nat x.width,nat y.width,nat w,nat pad] ++ (if guarded then #[nat rows] else #[])
        let arg := arg.push (nat b) ++ dims ++ #[x.value,y.value,x.proof,y.proof]
        ts := ts.set! i (← rule d f name arg w false true #[reNat x.width,yes])
      else if k == 11 then
        let x ← asBool d f a x
        let y ← if w == 1 then asBool d f b ts[b]! else pure ts[b]!
        let z ← if w == 1 then asBool d f c ts[c]! else pure ts[c]!
        let dims := if w == 1 then #[] else #[nat w]
        let arg := arg ++ #[nat b,nat c] ++ dims ++ #[x.value.appArg!, if w == 1 then y.value.appArg! else y.value,
          if w == 1 then z.value.appArg! else z.value, x.proof,y.proof,z.proof]
        ts := ts.set! i (← rule d f (if w == 1 then "bMux" else "wMux") arg w (w == 1))
      else
        let y := ts[b]!
        let arg := arg.push (nat b)
        if w == 1 && k ≤ 3 then
          let x ← asBool d f a x
          let y ← asBool d f b y
          let name := #["","bAnd","bOr","bXor"][k]!
          ts := ts.set! i (← rule d f name (arg ++ #[x.value.appArg!,y.value.appArg!,x.proof,y.proof]) 1 true)
        else
          let name := #["","wAnd","wOr","wXor","wadd","wsub","wmul","wshl","wshru","wshrs",
              "cat","","","","cmpeq","cmpne","cmpult","cmpule","cmpslt","cmpsle","","","","",
              "cmpugt","cmpuge","cmpsgt","cmpsge"][k]!
          if name.isEmpty then throwError "unimplemented gate {k} at {i}"
          let dims := if k == 10 then #[nat x.width,nat y.width] else #[nat x.width]
          ts := ts.set! i (← rule d f name (arg ++ dims ++ #[x.value,y.value,x.proof,y.proof]) w (k ≥ 14))
  return ts

structure Pair where
  size : Nat
  lhs : Expr
  rhs : Expr
  proof : Expr
  deriving Inhabited

def leaf (d f : Expr) (t : Term) (i j : Nat) : Pair :=
  let args := #[d,f,nat i,nat j,nat t.width,t.value,t.proof,yes,yes,reNat i]
  ⟨t.width, mkApp4 (mkConst ``Logic.cell) d f (nat j) (nat t.width), t.value,
    mkAppN (mkConst ``Logic.capture) args⟩

def combine (a b : Pair) : CommandElabM Pair := do
  let args := #[nat a.size,nat b.size,a.lhs,a.rhs,b.lhs,b.rhs,a.proof,b.proof]
  let mut body := (← getConstInfo ``Logic.join).type
  for _ in args do body := body.bindingBody!
  return ⟨a.size+b.size, body.appFn!.appArg!.instantiateRev args, body.appArg!.instantiateRev args,
    mkAppN (mkConst ``Logic.join) args⟩

partial def pack (p : Array Pair) (balance : Bool) : CommandElabM Pair := do
  if p.size == 1 then return p[0]!
  let n := if balance then p.size / 2 else p.size-1
  combine (← pack (p.extract 0 n) balance) (← pack (p.extract n p.size) balance)

def nums (s : String) := (s.splitOn " ").filterMap String.toNat? |>.toArray

def pairRule (n : Name) (args : Array Expr) (sz : Nat) : CommandElabM Pair := do
  let mut body := (← getConstInfo n).type
  for _ in args do body := body.bindingBody!
  return ⟨sz, body.appFn!.appArg!.instantiateRev args, body.appArg!.instantiateRev args, mkAppN (mkConst n) args⟩

def port (d f : Expr) (i : Nat) (x : Term) : CommandElabM Term :=
  rule d f "flag" #[nat i,x.value,x.proof] 1 true false

def band (d f : Expr) (i a b : Nat) (x y : Term) : CommandElabM Term :=
  rule d f "bAnd" #[nat i,nat a,nat b,x.value.appArg!,y.value.appArg!,x.proof,y.proof] 1 true

-- A mask is a bit of a word. For read/write memories the final guard
-- also tests the mode pin. Reconstruct both AND gates at their SSA IDs.
def transaction (d f : Expr) (ts : Array Term) (fields : Array Nat) : CommandElabM Pair := do
  let e := fields[0]!
  let a := fields[1]!
  let x := fields[2]!
  let width := fields[3]!
  let proj := fields[4]!
  let g := fields[5]!
  let mask := fields[6]!
  let mode := fields[7]!
  let mid := fields[8]!
  let row := fields[9]!
  let lane := fields[10]!
  let guard ← if mask == 0 then
    if mode == 0 then port d f e ts[e]!
    else band d f e g mode (← port d f g ts[g]!) (← port d f mode ts[mode]!)
  else do
    let h ← band d f mid g mask (← port d f g ts[g]!) ts[mask]!
    if mid == e then pure h else band d f e mid mode h (← port d f mode ts[mode]!)
  let data ← if row == 0 then pure ts[x]! else do
    rule d f "wExt" #[nat x,nat row,nat ts[row]!.width,nat (lane*width),nat width,ts[row]!.value,ts[row]!.proof] width
  let project := if proj == 0 then mkApp (mkConst ``Logic.identityWord) (nat width)
    else mkConst (Name.str `PrivateMap ("row" ++ toString (proj-1)))
  let addr := ts[a]!
  pairRule ``Logic.write #[d,f,nat e,nat a,nat x,nat addr.width,nat data.width,nat width,
    project,guard.value.appArg!,addr.value,data.value,guard.proof,addr.proof,data.proof,yes] (width+addr.width+1)

def bank (name design original : Name) (ops inputs results : String) (narrow : Bool) : CommandElabM Unit := do
  let d := mkConst design
  let prev := mkBVar 0
  let f := if narrow then mkApp (mkConst ``PrivateMap.view) prev else prev
  let ts ← derive d f prev (nums ops)
  let slots := nums results
  let mut fields := #[]
  let mut j := 0
  while j < slots.size do
    let i := slots[j]!
    let pos := slots[j+1]!
    let count := slots[j+2]!
    j := j + 3
    if count == 0 then
      fields := fields.push (leaf d f ts[i]! i pos)
    else
      let mut writes := #[]
      for _ in [:count] do
        writes := writes.push (← transaction d f ts (slots.extract j (j+11)))
        j := j+11
      let raw ← pack writes.reverse false
      fields := fields.push (← pairRule ``Logic.clear #[d,f,nat i,nat pos,nat raw.size,ts[i]!.value,
        raw.lhs,raw.rhs,ts[i]!.proof,raw.proof,yes] pos)
  let p ← pack fields true
  let rhs := mkAppN (mkConst original) ((nums inputs).map fun i =>
    if ts[i]!.value.isAppOfArity ``BitVec.ofNat 2 then ts[i]!.value else ts[i]!.value.appArg!)
  let ty := mkApp3 (mkConst ``Eq [.succ .zero]) (mkApp (mkConst ``BitVec) (nat p.size)) p.lhs rhs
  let dom := Lean.mkForall `_ .default (mkConst ``Nat) (mkConst ``Nat)
  let decl := Declaration.thmDecl {
    name, levelParams := [], type := mkForall `f .default dom ty,
    value := mkLambda `f .default dom p.proof }
  liftCoreM (Lean.addDecl decl)

end
end CIRCTSSA.Private.Terms
