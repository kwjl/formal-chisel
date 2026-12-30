import IssueViews
import BoomReorder

/-! Three identical integer ALU issue banks. All logic below is applied
to the independently translated status and physical-tag cuts. -/
namespace SailBridge.Issue
open IssueViews
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

abbrev B := BitVec 1
abbrev Idx := BitVec 7
abbrev Mask := BitVec 16

structure Slot where
  valid : B := 0
  issued : B := 0
  busy1 : B := 0
  busy2 : B := 0
  pred : B := 0
  alu : B := 0
  rob : Idx := 0
  dst : Idx := 0
  src : Idx := 0
  rhs : Idx := 0
  mask : Mask := 0
  ppred : BitVec 5 := 0
  ty1 : BitVec 2 := 0
  ty2 : BitVec 2 := 0
  child1 : BitVec 3 := 0
  child2 : BitVec 3 := 0

-- The rectangular slot pin lists use index order, regardless of priority.
open Lean in
local macro "slotArgs!" f:term "," s:term "," full:ident : term => do
  let mut args := #[]
  for j in [:16] do
    let k := Syntax.mkNumLit (toString j)
    let t ← `(($s $k))
    args := args ++ #[← `(($t).valid),← `(($t).issued),← `(($t).busy1),← `(($t).busy2),← `(($t).pred),
      ← `(($t).alu),← `(($t).rob),← `(($t).dst),← `(($t).src),← `(($t).rhs),← `(($t).mask)]
    if full.getId.eraseMacroScopes == `all then
      args := args ++ #[← `(($t).ppred),← `(($t).ty1),← `(($t).ty2),← `(($t).child1),← `(($t).child2)]
  `($f $args*)

structure Issued where
  grants : Mask
  valid : B
  rob : Idx
  dst : Idx
  src : Idx
  rhs : Idx
  mask : Mask
  deriving Repr, DecidableEq

def select (s : Nat → Slot) (squash : B) : Issued :=
  let (a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,v,r,x,y,z,t) := slotArgs! (selectHW squash), s, brief
  ⟨p ++ o ++ n ++ m ++ l ++ k ++ j ++ i ++ h ++ g ++ f ++ e ++ d ++ c ++ b ++ a,v,r,x,y,z,t⟩

def eligible (x : Slot) :=
  x.valid &&& x.alu &&& ~~~(x.issued ||| x.busy1 ||| x.busy2 ||| x.pred)

def requests (s : Nat → Slot) :=
  let e := fun i => eligible (s i)
  e 15 ++ e 14 ++ e 13 ++ e 12 ++ e 11 ++ e 10 ++ e 9 ++ e 8 ++
  e 7 ++ e 6 ++ e 5 ++ e 4 ++ e 3 ++ e 2 ++ e 1 ++ e 0

-- The least significant eligible slot wins, even if the port
-- subsequently squashes that grant. A squash suppresses valid.
theorem priority (s : Nat → Slot) (squash : B) :
    let out := select s squash
    let req := requests s
    out.grants = req &&& (-req) ∧
    out.grants &&& (out.grants - 1) = 0 ∧
    (out.valid = 1 ↔ squash = 0 ∧ req ≠ 0) := by
  simp only [select,selectHW,requests,eligible,B,Mask]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def carries (q : Issued) (x : Slot) :=
  q.rob = x.rob ∧ q.dst = x.dst ∧ q.src = x.src ∧ q.rhs = x.rhs ∧ q.mask = x.mask

theorem payload (s : Nat → Slot) (squash : B) :
    let out := select s squash
    let ok := fun i => out.grants.getLsbD i = true → carries out (s i)
    ok 0 ∧ ok 1 ∧ ok 2 ∧ ok 3 ∧ ok 4 ∧ ok 5 ∧ ok 6 ∧ ok 7 ∧
    ok 8 ∧ ok 9 ∧ ok 10 ∧ ok 11 ∧ ok 12 ∧ ok 13 ∧ ok 14 ∧ ok 15 := by
  simp only [select,selectHW,carries]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Check the actual BoomCore connections into each ALU arbitration
-- register, including simultaneous branch resolution and rebusy.
theorem capture (kill : B) (resolve miss : Mask) (a b c d h k : B) (br : BitVec 4)
    (op : BitVec 2) (sfb v r : B) (p : Idx) (ty1 ty2 : BitVec 2) (old q : Issued) :
    let (stall,live,idx,dst,src,rhs,mask) :=
      acceptHW kill resolve miss a b c d h k br op sfb v r p ty1 ty2
        old.valid old.rob old.dst old.src old.rhs old.mask q.valid q.rob q.dst q.src q.rhs q.mask
    let retry := v = 1 ∧ r = 1 ∧ ((ty1 = 0 ∧ p = old.src) ∨ (ty2 = 0 ∧ p = old.rhs))
    stall = 0 → ¬retry →
      (live = 1 ↔ q.valid = 1 ∧ kill = 0 ∧ miss &&& q.mask = 0) ∧
      idx = q.rob ∧ dst = q.dst ∧ src = q.src ∧ rhs = q.rhs ∧ mask = q.mask &&& ~~~resolve := by
  simp only [acceptHW]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Reassemble the four independent groups of next-state pins. No
-- movement, wakeup or issue decision is computed by these adapters.
abbrev Tail (α : Type) :=
  B × B × B × B × B × B × Idx × Idx × Idx × Idx × Mask × BitVec 5 ×
  BitVec 2 × BitVec 2 × BitVec 3 × BitVec 3 × α
abbrev Last :=
  B × B × B × B × B × B × Idx × Idx × Idx × Idx × Mask × BitVec 5 ×
  BitVec 2 × BitVec 2 × BitVec 3 × BitVec 3

def row {α} (xs : Tail α) : Slot × α :=
  let (a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,rest) := xs
  (⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩,rest)

def four (xs : Tail (Tail (Tail Last))) : List Slot :=
  let (x,one) := row xs
  let (y,two) := row one
  let (z,three) := row two
  let (a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p) := three
  [x,y,z,⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩]

structure Bank where
  ready : Nat → B := fun _ => 0
  space : Nat → B := fun _ => 0
  slots : Nat → Slot := fun _ => {}

structure Env where
  reset : B := 0
  squash : B := 0
  miss : Mask := 0
  resolve : Mask := 0
  flush : B := 0
  wake : B := 0
  tag : Idx := 0
  first : Slot := {}
  second : Slot := {}
  third : Slot := {}

-- Only ordinary non-fence, non-exception ALU dispatches. Hold
-- rebusys and unused wakeup inputs low. Port 1 can wake either source.
local macro "dispatch!" f:term "," x:term : term =>
  `($f ($x).valid 0 0 0 ($x).busy1 ($x).busy2 ($x).pred ($x).alu
    ($x).rob ($x).dst ($x).src ($x).rhs ($x).mask ($x).ppred
    ($x).ty1 ($x).ty2 ($x).child1 ($x).child2)

local macro "stepPins!" f:term "," q:term "," e:term : term =>
  `(slotArgs!
    (dispatch! (dispatch! (dispatch!
      ($f ($e).reset ($e).squash ($e).miss ($e).resolve ($e).flush 0 0 0 0
        0 0 ($e).wake ($e).tag 0 0 0 0 0 0
        (($q).ready 0) (($q).ready 1) (($q).ready 2)
        (($q).space 0) (($q).space 1) (($q).space 2) (($q).space 3)
        (($q).space 4) (($q).space 5) (($q).space 6) (($q).space 7)), ($e).first), ($e).second), ($e).third),
     ($q).slots, all)

def advance (q : Bank) (e : Env) : Bank :=
  let (a,b,c,d,f,g,h,i,j,k,l,rest) := stepPins! bankHW0, q, e
  let rows := four rest ++ four (stepPins! bankHW1, q, e) ++
    four (stepPins! bankHW2, q, e) ++ four (stepPins! bankHW3, q, e)
  ⟨fun r => [a,b,c][r]?.getD 0,fun r => [d,f,g,h,i,j,k,l][r]?.getD 0,
    fun r => rows[r]?.getD {}⟩

def out (q : Bank) := select q.slots 0

structure System where
  banks : Nat → Bank := fun _ => {}
  sels : Nat → BitVec 3 := fun _ => 0

structure Route where
  sels : Nat → BitVec 3
  ready : Nat → B
  sent : Nat → Nat → B

def route (q : System) (e : Env) : Route :=
  let (a,b,c,d,f,g,h,i,j,k,l,m,n,o,p) :=
    rotateHW e.reset (q.sels 0) (q.sels 1) (q.sels 2) e.first.valid e.second.valid e.third.valid
      ((q.banks 0).ready 0) ((q.banks 0).ready 1) ((q.banks 0).ready 2)
      ((q.banks 1).ready 0) ((q.banks 1).ready 1) ((q.banks 1).ready 2)
      ((q.banks 2).ready 0) ((q.banks 2).ready 1) ((q.banks 2).ready 2)
  ⟨fun r => [a,b,c][r]?.getD 0,fun r => [d,f,g][r]?.getD 0,
   fun r s => [h,i,j,k,l,m,n,o,p][r*3+s]?.getD 0⟩

def broadcast (s : Slot) (valid : B) : Slot :=
  let (_,_,_,a,b,c,d,e,f,g,h,i,j,k,l,m,n) :=
    payloadHW 0 0 0 s.busy1 s.busy2 s.pred s.alu s.rob s.dst s.src s.rhs s.mask
      s.ppred s.ty1 s.ty2 s.child1 s.child2
  ⟨valid,0,a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩

theorem direct (s : Slot) (valid : B) :
    broadcast s valid = {s with valid := valid, issued := 0} := by rfl

def step (q : System) (e : Env) : System :=
  let w := route q e
  let next := fun i => advance (q.banks i)
    {e with first := broadcast e.first (w.sent i 0),
            second := broadcast e.second (w.sent i 1),
            third := broadcast e.third (w.sent i 2)}
  ⟨next,w.sels⟩

def fire (q : System) (i : Nat) := out (q.banks i)

def init : System := step (step (step {} {reset := 1}) {}) {}

def blocker : Env := {second := {valid := 1, alu := 1, rob := 1, dst := 41}}
def pair : Env :=
  {squash := 1, first := {valid := 1, alu := 1, rob := 4, dst := 32, rhs := 1},
    third := {valid := 1, alu := 1, rob := 6, dst := 33, rhs := 2}}

def prior := step init blocker
def together := step prior pair
def later := step together {}
def done := step later {}


-- Real bank grants, including both contested slots, the one-cycle
-- global squash and age-preserving movement through the collapsing bank.
def contest :=
  (route init blocker).ready 1 = 1 ∧
  (route prior pair).ready 0 = 1 ∧ (route prior pair).ready 2 = 1 ∧
  (select (prior.banks 0).slots pair.squash).valid = 0 ∧
  requests (together.banks 0).slots = 0x2800 ∧
  fire together 0 = ⟨0x0800,1,1,41,0,0,0⟩ ∧ (fire together 1).valid = 0 ∧
  (fire later 1).valid = 0 ∧ (fire later 2).valid = 0 ∧
  (fire done 0).valid = 0 ∧ (fire done 1).valid = 0 ∧ (fire done 2).valid = 0

theorem reversed : contest ∧
    fire together 2 = ⟨0x8000,1,6,33,0,2,0⟩ ∧
    fire later 0 = ⟨0x0400,1,4,32,0,1,0⟩ := by
  unfold contest
  native_decide

-- A busy source first rejects a wakeup for a different tag, then
-- wakes after a match. It disappears if misprediction wins instead.
def waiting : System := step init
  {second := {valid := 1, alu := 1, rob := 9, dst := 44, src := 28, busy1 := 1, mask := 4}}
def wrong := step waiting {wake := 1, tag := 29}
def wake := step wrong {wake := 1, tag := 28}
def killed := step wrong {wake := 1, tag := 28, miss := 4}
def resolved := step wrong {wake := 1, tag := 28, resolve := 4}

theorem speculation :
    (fire waiting 0).valid = 0 ∧ (fire wrong 0).valid = 0 ∧
    fire wake 0 = ⟨0x0100,1,9,44,28,0,4⟩ ∧
    fire resolved 0 = ⟨0x0100,1,9,44,28,0,0⟩ ∧
    (fire killed 0).valid = 0 ∧ (fire (step killed {}) 0).valid = 0 := by
  native_decide

-- An accepting ALU with an idle old register, no replay and no
-- misprediction. Its next arbitration pins are the actual inputs to
-- the read stage in the two-writer witness.
def accepted (q : Issued) : Issued :=
  let (_,live,rob,dst,src,rhs,mask) :=
    acceptHW 0 0 0 1 1 1 1 0 0 0 0 0 0 0 0 0 0
      0 0 0 0 0 0 q.valid q.rob q.dst q.src q.rhs q.mask
  ⟨q.grants,live,rob,dst,src,rhs,mask⟩

theorem accepted_eq (q : Issued) : accepted q = q := by
  cases q
  simp only [accepted,acceptHW,Issued.mk.injEq]
  bv_decide

open IntegerHW Sequence Retirement.BoomReach
noncomputable section

-- Read the issue pins as physical source and destination tags at the
-- ALU cut. Keep the mapping from these uops to the two instruction
-- words explicit. The ROB and physical file proof uses these two lanes.
def launch (q : BankState) (i : Retirement.BoomReach.Issue) (u : Issued) :=
  let actual := {q with spare := u.dst}
  let tags := fun r => if r = a i.word then u.src else if r = b i.word then u.rhs else q.map r
  let src := {sources actual with tags := pack tags}
  let (x,y,z) := Retirement.place i.lane
    (Retirement.fromFile i.lane i.env i.word src u.dst) off off
  RetireHW.write x y z i.lane

theorem launched (q : BankState) (i : Retirement.BoomReach.Issue) (u : Issued)
    (dst : u.dst = q.spare) (left : u.src = q.map (a i.word)) (right : u.rhs = q.map (b i.word)) :
    launch q i u = wb q i := by
  have tags : (fun r => if r = a i.word then u.src else if r = b i.word then u.rhs else q.map r) =
      q.map := by
    funext r
    split
    · subst r; exact left
    · split
      · subst r; exact right
      · rfl
  unfold launch
  rw [tags,dst]
  rfl

theorem scheduled (x y : BoomExtra) :
    let m := {Sequence.reset with pc := 0x80000000}
    let q := initial m
    let i : Retirement.BoomReach.Issue := ⟨0x00100093,.first,x⟩
    let j : Retirement.BoomReach.Issue := ⟨0x00200093,.third,y⟩
    let p := accepted (fire together 2)
    let r := accepted (fire later 0)
    let rf := Retirement.Operands.physical
      (Retirement.Operands.physical q.rf (launch (early q i 33) j p)) (launch q i r)
    let t := late q i 33
    p.valid = 1 ∧ r.valid = 1 ∧
    ∃ z last, run [i.word,j.word] 2 (setupState m) = .ok () z ∧ StateOK last z ∧
      Retirement.History [i.word,j.word] m 0
        [seen q i m.pc 0 rf,seen t j (m.pc+4) 1 rf] last ∧ rf p.dst = last.reg 1 := by
  obtain ⟨_,p,r⟩ := SailBridge.Issue.reversed
  let m := {Sequence.reset with pc := 0x80000000}
  let q := initial m
  let i : Retirement.BoomReach.Issue := ⟨0x00100093,.first,x⟩
  let j : Retirement.BoomReach.Issue := ⟨0x00200093,.third,y⟩
  have eq (k : BitVec 5) (h : d i.word ≠ k) : (early q i 33).map k = q.map k := by
    dsimp only [early,late,next,replace]
    split
    · rfl
    · exact if_neg h
  have young := launched (early q i 33) j (fire together 2) (by rw [p]; rfl)
    (by rw [p,eq _ (by simp only [i,j,a,d]; decide)]; dsimp only [q,initial,j]; decide)
    (by rw [p,eq _ (by simp only [i,j,b,d]; decide)]; dsimp only [q,initial,j]; decide)
  have old := launched q i (fire later 0) (by rw [r]; rfl)
    (by rw [r]; dsimp only [q,initial,i]; decide)
    (by rw [r]; dsimp only [q,initial,i]; decide)
  dsimp only
  rw [accepted_eq,accepted_eq,young,old,p,r]
  exact ⟨rfl,rfl,twoWriters x y⟩

end
end SailBridge.Issue
