import FreeList

/-! The entire three-lane integer RenameFreeList transition, including
simultaneous delayed ROB returns, despeculation and branch controls. -/
namespace SailBridge.Provenance
open FreeList FreeListViews
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option compiler.extract_closed false

structure Bus where
  x : Bit := 0
  y : Bit := 0
  z : Bit := 0
  branch : Tag := 0
  redirect : Bit := 0
  rollback : Bit := 0
  first : Bit × Tag := (0,0)
  second : Bit × Tag := (0,0)
  third : Bit × Tag := (0,0)
  giveA : Grant := (0,0)
  giveB : Grant := (0,0)
  giveC : Grant := (0,0)
  specA : Grant := (0,0)
  specB : Grant := (0,0)
  specC : Grant := (0,0)

def step (q : State) (i : Bus) (rst : Bit := 0) : Result :=
  let s := q.branch
  let (a,p,b,r,c,t,dbg,free,pending,
       d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,
       u,j,v,k,w,l,x,h,y,g,z,f) :=
    transition rst i.x i.y i.z i.branch i.redirect i.rollback
      i.first.1 i.first.2 i.second.1 i.second.2 i.third.1 i.third.2
      i.giveA.1 i.giveA.2 i.giveB.1 i.giveB.2 i.giveC.1 i.giveC.2
      i.specA.1 i.specA.2 i.specB.1 i.specB.2 i.specC.1 i.specC.2
      q.avail q.pending (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
      (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15)
      q.a.1 q.a.2 q.b.1 q.b.2 q.c.1 q.c.2 q.x.1 q.x.2 q.y.1 q.y.2 q.z.1 q.z.2
  let bank (e : Tag) := match e.toNat with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3
    | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7
    | 8 => d8 | 9 => d9 | 10 => d10 | 11 => d11
    | 12 => d12 | 13 => d13 | 14 => d14 | _ => d15
  ⟨(a,p),(b,r),(c,t),dbg,⟨free,pending,bank,(u,j),(v,k),(w,l),(x,h),(y,g),(z,f)⟩⟩

abbrev Cell := BitVec 7

def has (v : Mask) (p : Cell) := (v >>> (0#93 ++ p)).getLsbD 0 = true
def offers (g : Grant) (p : Cell) := g.1 = 1 ∧ g.2 = p
def held (q : State) (p : Cell) := offers q.a p ∨ offers q.b p ∨ offers q.c p
def available (q : State) (p : Cell) := has q.avail p ∨ held q p
def granted (q : State) (i : Bus) (p : Cell) :=
  (i.x = 1 ∧ offers q.a p) ∨ (i.y = 1 ∧ offers q.b p) ∨ (i.z = 1 ∧ offers q.c p)

def good (q : State) (p : Cell) :=
  (offers q.a p → ¬offers q.b p ∧ ¬offers q.c p) ∧
  (offers q.b p → ¬offers q.c p) ∧ (held q p → ¬has q.avail p)

theorem resetPool (q : State) (i : Bus) (p : Cell) :
    good (step q i 1).new p ∧ (available (step q i 1).new p ↔ 32 ≤ p ∧ p < 100) := by
  simp only [good,available,held,has,offers,step,transition,Cell,Mask,Bit]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Selection and the three holding registers do not consult the return
-- ports until the following edge.
def plain (q : State) (i : Bus) :=
  step {q with x := (0,0),y := (0,0),z := (0,0)}
    {i with redirect := 0,rollback := 0}

theorem update (q : State) (i : Bus) (p : Cell) (ok : good q p) :
    good (plain q i).new p ∧
    (available (plain q i).new p ↔ available q p ∧ ¬granted q i p) := by
  simp only [good,available,held,has,offers,plain,granted,step,transition,Cell,Mask,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end SailBridge.Provenance
