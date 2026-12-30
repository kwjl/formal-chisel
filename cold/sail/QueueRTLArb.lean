import QueueRTL

/-! Tie the two DCache response channels and the clocked LSU integer
reply to the load queue. A short response has priority over a refill,
which may only fire when w1 is clear. -/
noncomputable section
namespace SailBridge.QueueRTL
open QueueRTLViews
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem wired (h r : Port) (v : Bit) (rob dst : BitVec 7) (d : Data) (mask : BitVec 16) :
    tile h.present h.load h.store h.tag h.word r.present r.load r.store r.tag r.word
      v rob dst d mask =
    (h.present,h.load,h.store,h.tag,h.word,r.present,r.load,r.store,r.tag,r.word,
      v,rob,dst,d,mask) := rfl

theorem crossedTag :
    crossed 1 1 0 3 7 1 1 0 4 9 0 0 0 0 0 ≠ tile 1 1 0 3 7 1 1 0 4 9 0 0 0 0 0 := by
  intro h
  have wrong : (4#6) = 3 := congrArg (fun x => x.2.2.2.1) h
  contradiction

structure Store where
  fire : Bit
  retry : Bit
  miss : Bit
  ptr : Ptr
  retryPtr : Ptr
  address : BitVec 32
  size : BitVec 2
  retrySize : BitVec 2
  load : Bit
  loadEx : Bit
  loadRetry : Bit
  loadWake : Bit
  released : Bit
  line : BitVec 32
  paddr : Addr
  loadSize : BitVec 2
  retryLoadSize : BitVec 2
  wakeSize : BitVec 2

def cam (u : Store) :=
  search u.fire u.retry u.miss u.ptr u.retryPtr u.address u.size u.retrySize
    u.load u.loadEx u.loadRetry u.loadWake u.released u.line u.paddr
    u.loadSize u.retryLoadSize u.wakeSize

def sd (u : Store) := u.miss = 0 ∧
  (u.fire = 1 ∧ u.size = 3 ∨ u.fire = 0 ∧ u.retry = 1 ∧ u.retrySize = 3)
def choice (u : Store) := if u.fire = 1 then u.ptr else u.retryPtr

theorem searched (u : Store) (active : sd u) :
    cam u = (1,choice u,0#8 ++ u.address,255) := by
  simp only [cam,search,sd,choice,Prod.mk.injEq] at *
  bv_decide -structures -enums

structure Response where
  hit : Port
  refill : Port
  blocked : Bit
  forwarded : Bit
  destType : BitVec 2
  addr : Addr
  size : BitVec 2
  signed : Bit
  forwardedWord : Data
  branch : BitVec 16
  wrong : BitVec 16
  exception : Bit
  integer : Bit
  fp : Bit

def response (r : Response) :=
  reply r.hit.present r.hit.load r.hit.store r.hit.word
    r.refill.present r.refill.load r.refill.store r.refill.word
    r.blocked r.forwarded r.destType r.addr r.size r.signed r.forwardedWord
    r.branch r.wrong r.exception r.integer r.fp

def drive (b : Bus) (u : Store) (r : Response) : Bus :=
  let st := cam u
  let out := response r
  {b with
    store := st.1,ptr := st.2.1,addr := st.2.2.1,mask := st.2.2.2,released := u.released,
    hit := r.hit,refill := r.refill,blocked := r.blocked,forwarded := r.forwarded,
    integer := out.1,fp := out.2.1}

def delivered (r : Response) := (response r).2.2.1
def data (r : Response) := (response r).2.2.2.1
def safe (r : Response) := r.exception = 0 ∧ r.branch &&& r.wrong = 0
def allowed (i : Id) (b : Bus) :=
  responding i b = true ∧ (selected b).store = 0

theorem receive (i : Id) (b : Bus) (u : Store) (r : Response)
    (hit : allowed i (drive b u r)) (integer : r.integer = 1) :
    (drive b u r).integer = 1 ∧ data r = (selected (drive b u r)).word ∧
    (delivered r = 1 ↔ safe r) := by
  simp only [allowed,drive,responding,accepted,selected,response,delivered,data,reply,safe,Bit] at *
  bv_decide -structures -enums

theorem forward (i : Id) (b : Bus) (u : Store) (r : Response)
    (used : bypass i (drive b u r) = true) (integer : r.destType = 0)
    (wide : r.size = 3) (aligned : r.addr.extractLsb' 0 3 = 0) :
    data r = r.forwardedWord ∧ (delivered r = 1 ↔ safe r) := by
  simp only [bypass,drive,accepted,selected,response,delivered,data,reply,safe,Bit] at *
  bv_decide -structures -enums

theorem priority (b : Bus) (u : Store) (r : Response) :
    let bus := drive b u r
    ((response r).2.2.2.2 = 1 ↔ r.hit.present = 0 ∧ r.blocked = 0) ∧
    (accepted bus = true ↔ r.hit.present = 1 ∨
      (response r).2.2.2.2 = 1 ∧ r.refill.present = 1) := by
  simp only [accepted,drive,response,reply,Bit]
  bv_decide -structures -enums

def alarm (q : Id → Cell) (inputs : Id → Slot) :=
  ordering
    (q 0).fail (q 1).fail (q 2).fail (q 3).fail (q 4).fail (q 5).fail
    (q 6).fail (q 7).fail (q 8).fail (q 9).fail (q 10).fail (q 11).fail
    (q 12).fail (q 13).fail (q 14).fail (q 15).fail (q 16).fail (q 17).fail
    (q 18).fail (q 19).fail (q 20).fail (q 21).fail (q 22).fail (q 23).fail
    (inputs 0).live (inputs 1).live (inputs 2).live (inputs 3).live (inputs 4).live (inputs 5).live
    (inputs 6).live (inputs 7).live (inputs 8).live (inputs 9).live (inputs 10).live (inputs 11).live
    (inputs 12).live (inputs 13).live (inputs 14).live (inputs 15).live (inputs 16).live (inputs 17).live
    (inputs 18).live (inputs 19).live (inputs 20).live (inputs 21).live (inputs 22).live (inputs 23).live

theorem alarmed (i : Id) (q : Id → Cell) (inputs : Id → Slot)
    (failed : (q i).fail = 1) (live : (inputs i).live = 1) :
    alarm q inputs = 1 := by
  have all : ∀ i : Id, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by decide
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [alarm,ordering,live,failed]
    bv_decide -structures -enums

end SailBridge.QueueRTL
