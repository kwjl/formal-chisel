import FreeListViews

/-! Integer free-list feedback with no concurrent ROB returns.
The initial register contents, including all 16 branch allocation masks
and the delayed deallocation ports, need not be initialized. -/
namespace SailBridge.FreeList
open FreeListViews
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

abbrev Mask := BitVec 100
abbrev Tag := BitVec 4
abbrev Bit := BitVec 1
abbrev Grant := Bit × BitVec 7

structure State where
  avail : Mask
  pending : Mask
  branch : Tag → Mask
  a : Grant
  b : Grant
  c : Grant
  x : Grant
  y : Grant
  z : Grant

structure Ctrl where
  reset : Bit := 0
  req : Bit := 0
  req1 : Bit := 0
  req2 : Bit := 0
  tag : Tag := 0
  mark : Bit := 0
  redirect : Bit := 0
  undo : Bit := 0

structure Result where
  a : Grant
  b : Grant
  c : Grant
  debug : Mask
  new : State

def tick (q : State) (i : Ctrl) : Result :=
  let s := q.branch
  let (a,p,b,r,c,t,dbg,free,pending,
       d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,
       u,j,v,k,w,l,x,h,y,g,z,f) :=
    transition i.reset i.req i.req1 i.req2 i.tag i.redirect i.undo
      i.mark i.tag 0 0 0 0
      0 0 0 0 0 0 0 0 0 0 0 0
      q.avail q.pending (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
      (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15)
      q.a.1 q.a.2 q.b.1 q.b.2 q.c.1 q.c.2 q.x.1 q.x.2 q.y.1 q.y.2 q.z.1 q.z.2
  let bank (e : Tag) := match e.toNat with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3
    | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7
    | 8 => d8 | 9 => d9 | 10 => d10 | 11 => d11
    | 12 => d12 | 13 => d13 | 14 => d14 | _ => d15
  ⟨(a,p),(b,r),(c,t),dbg,⟨free,pending,bank,(u,j),(v,k),(w,l),(x,h),(y,g),(z,f)⟩⟩

theorem grant (q : State) (i : Ctrl) :
    (tick q i).a = q.a ∧ (tick q i).b = q.b ∧ (tick q i).c = q.c := by
  exact ⟨rfl,rfl,rfl⟩

def lo : Mask := 0xffffffff
def ready (x : Grant) := x.1 = 1 → 32 ≤ x.2 ∧ x.2 < 100

def clean (q : State) :=
  q.avail &&& lo = 0 ∧ ready q.a ∧ ready q.b ∧ ready q.c ∧
  q.x.1 = 0 ∧ q.y.1 = 0 ∧ q.z.1 = 0

theorem reset (q : State) : clean (tick q {reset := 1}).new := by
  simp only [clean,ready,tick,transition,lo]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem safe (q : State) (i : Ctrl) (init : clean q) (noMiss : i.redirect = 0) (noUndo : i.undo = 0) :
    clean (tick q i).new := by
  simp only [clean,ready,tick,transition,lo,Mask,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- The held allocation on port zero survives a redirect with no
-- simultaneous requests. Use the actual post-edge selector at resume.
theorem held (q : State) (tag : Tag) (valid : q.a.1 = 1) :
    (tick q {redirect := 1, tag := tag}).new.a = q.a := by
  apply Prod.ext <;> simp only [tick,transition,Bit] at * <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- A concrete run exercises the delayed selection registers, allocation
-- masks and the physical recovery path. No pending committed returns.
def empty : State :=
  ⟨0,0,fun _ => 0,(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)⟩

def filled := (tick (tick empty {reset := 1}).new {mark := 1}).new
def allocated := (tick filled {req := 1}).new
def redirected := (tick allocated {redirect := 1}).new

theorem allocation :
    filled.a = (1,32) ∧ filled.b = (1,33) ∧ filled.c = (1,34) ∧
    allocated.a = (1,35) ∧ allocated.pending = 0x100000000 ∧
    allocated.branch 0 = 0x100000000 ∧
    redirected.a = (1,35) ∧ redirected.pending = 0 ∧ redirected.branch 0 = 0 ∧
    (tick redirected {}).debug = ~~~lo := by
  native_decide

end SailBridge.FreeList
