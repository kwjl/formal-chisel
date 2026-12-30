import QueueRTLViews

/-! BOOM load queue ordering, observation and response arbitration
from all 24 register cones in the linked LSU. -/
noncomputable section
namespace SailBridge.QueueRTL
open QueueRTLViews
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

abbrev Bit := BitVec 1
abbrev Ptr := BitVec 6
abbrev Idx := BitVec 5
abbrev Addr := BitVec 40
abbrev Mask := BitVec 8
abbrev Data := BitVec 64
abbrev Id := Fin 24

structure Cell where
  fail : Bit
  observed : Bit
  success : Bit

structure Slot where
  live : Bit
  known : Bit
  virt : Bit
  addr : Addr
  mask : Mask
  bound : Ptr
  tail : Ptr
  executed : Bit
  bypassed : Bit
  fromSt : Ptr

structure Dispatch where
  fire : Bit
  load : Bit
  ptr : Ptr

structure Port where
  present : Bit
  load : Bit
  store : Bit
  tag : Ptr
  word : Data

structure Bus where
  store : Bit
  ptr : Ptr
  addr : Addr
  mask : Mask
  loadRisk : Bit
  storeRisk : Bit
  forwardTag : Ptr
  a : Dispatch
  b : Dispatch
  c : Dispatch
  released : Bit
  hit : Port
  refill : Port
  blocked : Bit
  integer : Bit
  fp : Bit
  forwarded : Bit

def idx (i : Id) := BitVec.ofNat 5 i.val
def low (i : Ptr) := i.extractLsb' 0 5
def alloc (i : Id) (d : Dispatch) :=
  d.fire == 1 && d.load == 1 && low d.ptr == idx i

def reuse (i : Id) (b : Bus) := alloc i b.a || alloc i b.b || alloc i b.c
def later (p q : Ptr) := if p.getLsbD 5 == q.getLsbD 5 then
    BitVec.ult (low q) (low p) else BitVec.ult (low p) (low q)
def stale (s : Slot) (b : Bus) :=
  s.bypassed == 0 || (s.fromSt != b.ptr &&
    (later b.ptr s.fromSt ^^ later s.tail s.fromSt ^^ later s.tail b.ptr))
def sameLine (s : Slot) (b : Bus) :=
  s.live == 1 && s.known == 1 && s.virt == 0 &&
  s.addr.extractLsb' 6 34 == b.addr.extractLsb' 6 34

def conflict (s : Slot) (b : Bus) (x : Cell) :=
  b.store == 1 && sameLine s b && (s.executed == 1 || x.success == 1) &&
  later s.bound b.ptr && s.addr.extractLsb' 3 3 == b.addr.extractLsb' 3 3 &&
  (s.mask &&& b.mask) != 0 && stale s b

def losingForward (i : Id) (b : Bus) :=
  low b.forwardTag == idx i && (b.loadRisk == 1 || b.storeRisk == 1)

def selected (b : Bus) : Port :=
  let choose := fun {α : Type} (p : Port → α) => if b.hit.present = 1 then p b.hit else p b.refill
  ⟨choose Port.present,choose Port.load,choose Port.store,choose Port.tag,choose Port.word⟩
def accepted (b : Bus) :=
  b.hit.present == 1 || (b.blocked == 0 && b.refill.present == 1)
def responding (i : Id) (b : Bus) :=
  accepted b && (selected b).load == 1 && low (selected b).tag == idx i
def bypass (i : Id) (b : Bus) :=
  !(accepted b && ((selected b).load == 1 || (selected b).store == 1)) &&
  b.forwarded == 1 && low b.forwardTag == idx i

def spec (i : Id) (s : Slot) (b : Bus) (x : Cell) : Cell :=
  ⟨.ofBool (losingForward i b || conflict s b x || (!reuse i b && x.fail == 1)),
   .ofBool ((b.released == 1 && sameLine s b) || (!reuse i b && x.observed == 1)),
   .ofBool (bypass i b || (if responding i b then b.integer == 1 || b.fp == 1
     else !reuse i b && x.success == 1))⟩

def row (i : Id) := match i.val with
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | 9 => row9
  | 10 => row10
  | 11 => row11
  | 12 => row12
  | 13 => row13
  | 14 => row14
  | 15 => row15
  | 16 => row16
  | 17 => row17
  | 18 => row18
  | 19 => row19
  | 20 => row20
  | 21 => row21
  | 22 => row22
  | _ => row23

def tick (i : Id) (s : Slot) (b : Bus) (x : Cell) : Cell :=
  let y := row i b.store b.ptr b.addr b.mask b.loadRisk b.storeRisk b.forwardTag
    b.a.fire b.a.load b.a.ptr b.b.fire b.b.load b.b.ptr b.c.fire b.c.load b.c.ptr
    s.live s.known s.virt s.addr s.mask s.bound s.tail s.executed x.success s.bypassed
    s.fromSt x.fail x.observed b.released
    b.hit.present b.hit.tag b.hit.load b.refill.present b.refill.tag b.refill.load
    b.blocked b.integer b.fp b.forwarded b.hit.store b.refill.store
  ⟨y.1,y.2.1,y.2.2⟩

theorem cell_eq (x y : Cell) (a : x.fail = y.fail ∧ x.observed = y.observed ∧
    x.success = y.success) : x = y := by
  cases x; cases y; simp_all

theorem exactRow (i : Id) (s : Slot) (b : Bus) (x : Cell) :
    tick i s b x = spec i s b x := by
  apply cell_eq
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    simp only [tick,row,idx,h,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,
      spec,losingForward,low,conflict,sameLine,later,stale,reuse,alloc,bypass,responding,
      accepted,selected,Bit,Ptr,Mask]
    bv_decide -structures -enums
end SailBridge.QueueRTL
