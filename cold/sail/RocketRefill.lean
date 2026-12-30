import RocketRefillViews
import RocketFreshPath

/-! GrantData at the DCache: match the refill index to the acquired
line and characterize actual array writes, including E backpressure. -/
noncomputable section
namespace SailBridge.RocketRefill
open RocketFresh RocketRefillViews

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

abbrev Sector := BitVec 2
abbrev Phys := BitVec 32

def base (a : Addr) : Phys := a.extractLsb' 6 26 ++ 0#6
def addr (a : Addr) (k : Sector) := command 0 0 0 (base a) k

-- The S2 victim latch is written by a cached A transfer, not the D beat.
structure Front where
  tag : Tag
  nack : Half
  live : Half
  cmd : BitVec 5
  address : Addr
  uncached : Addr
  hitMask : BitVec 4

def issue (i : Front) (a : Addr) (w : Way) (old : BitVec 4) (offer ready cacheable fire : Half) :=
  retain offer i.tag i.nack ready cacheable w 0 i.hitMask old 5 i.live i.cmd i.address 0 a i.uncached 3 fire

theorem acquired (i : Front) (a : Addr) (w : Way) (old : BitVec 4)
    (hold : i.live &&& ~~~i.nack = 0) :
    issue i a w old 1 1 1 0 = (base a,6,6,0,one w,0,a) := by
  simp only [issue,retain,one,base,Prod.mk.injEq,Half,Addr,Way] at *
  bv_decide -structures -enums

-- No replacement of this cached command, even as D.fire varies.
theorem retained (i : Front) (a : Addr) (w r : Way) (offer ready cacheable fire : Half)
    (hold : i.live &&& ~~~i.nack = 0) (stable : offer &&& ready &&& cacheable = 0) :
    (issue i a r (one w) offer ready cacheable fire).2.2.2.2 = (one w,0,a) := by
  simp only [issue,retain,one,Prod.mk.injEq,Half,Addr,Way] at *
  bv_decide -structures -enums

theorem location (a : Addr) (k : Sector) :
    addr a k = a.extractLsb' 6 26 ++ k ++ 0#4 := by
  unfold addr command base
  bv_decide

-- One matching manager read response, with arbitrary old contents.
def drive (v : Half) (old d : Beat) (ready : Half) :=
  let saved := capture old d 0 1 1 0
  tile v 5 0 6 0 0 (send 5 0 0 0 saved.1) ready

theorem payload (v : Half) (old d : Beat) (ready : Half) :
    drive v old d ready = (v,5,0,6,0,0,d,ready) := by
  simp only [drive,capture,send,tile,Prod.mk.injEq,Half,Beat] at *
  bv_decide

structure Cycle where
  valid : Half
  eReady : Half
  release : BitVec 4
  old : Beat
  arb : Inputs
  tagValid : Half
  idx : Index
  other : Entry
  way : BitVec 4
  block : Half
  s1 : Half

structure Pins where
  ready : Half
  eValid : Half
  count : Byte
  active : Half
  write : Half
  insert : Half
  sector : BitVec 12
  publish : Half
  tag : Entry

-- State before beat k of a 64-byte line. The counter descends 0,3,2,1.
def count (k : Sector) : Byte := (-k).zeroExtend 8
def active (k : Sector) := BitVec.ofBool (k != 0)

def control (a : Addr) (k : Sector) (u : Cycle) : Pins :=
  let (v,op,p,n,_,denied,_,_) := drive u.valid u.old 0 0
  let (r,e,c,run,f,i,s,t,b) := grant 0 v op p n denied u.eReady u.release u.block u.s1 0 a
    (count k) (active k) u.arb.store.valid
  ⟨r,e,c,run,f,i,s,t,b⟩

abbrev fire (u : Cycle) (b : Pins) := u.valid &&& b.ready = 1

theorem accepted (a : Addr) (k : Sector) (u : Cycle) :
    let b := control a k u
    (fire u b ↔ u.valid = 1 ∧ u.arb.store.valid = 0 ∧
      (k ≠ 0 ∨ u.eReady = 1) ∧ u.release ≠ 1 ∧ u.release ≠ 6 ∧ u.release ≠ 9) ∧
    b.sector = (addr a k).extractLsb' 0 12 ∧ b.insert = 1 ∧
    b.tag = (2#2 ++ a.extractLsb' 12 20) ∧
    (fire u b → b.count = count (k+1) ∧ b.active = active (k+1) ∧
      b.write = 1 ∧ (b.publish = 1 ↔ k = 3)) ∧
    (¬fire u b → b.count = count k ∧ b.active = active k ∧ b.publish = 0 ∧
      (u.arb.store.valid = 0 → b.write = 1 → k = 0 ∧ u.eReady = 0)) := by
  simp only [control,payload,grant,fire,count,active,addr,base,command,Sector,Half,Byte] at *
  bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst

theorem reversed :
    let x := grant 0 1 5 0 6 0 1 0 0 0 0 0 0 0 0
    let y := RocketRefillViews.reverse 0 1 5 0 6 0 1 0 0 0 0 0 0 0 0
    x.2.2.2.2.2.2.1 = 0 ∧ y.2.2.2.2.2.2.1 = 48 := by decide

def dataPort (a : Addr) (w : Way) (k : Sector) (d : Beat) (u : Cycle) : Request :=
  let b := control a k u
  let (_,_,_,_,_,_,data,_) := drive u.valid u.old d b.ready
  (dispatch {u.arb with refill := ⟨b.write,b.sector,b.insert,data,3,255,one w⟩}).1

-- Reset sweep, hit update and probe metadata writers are idle. Tag reads
-- (including CPU reads) can still be contending with the publication.
def metaPort (a : Addr) (w : Way) (k : Sector) (u : Cycle) : Access :=
  let b := control a k u
  let (r,v,m,z,x) := RocketRefillViews.metadata b.publish b.tag 0 0 u.tagValid
    u.other u.other u.idx u.idx u.idx u.way u.way 0 a (one w) u.arb.valid u.arb.addr
  ⟨r,v,m,z,x⟩

def chosen (a : Addr) := a.extractLsb' 4 2

-- Data arbitration can block D. A stalled first beat can still write
-- its own sector when E is backpressured.
theorem writesBeat (a : Addr) (w : Way) (k : Sector) (d : Beat) (u : Cycle)
    (l : Lane) (go : fire u (control a k u)) :
    let c := cell a w l
    let p := dataPort a w k d u
    (writes p c = true ↔ chosen a = k) ∧
    sent p c = (d >>> (half a ++ l ++ 0#3)).extractLsb' 0 8 := by
  have f := accepted a k u
  have idle := (f.1.mp go).2.1
  have wr := (f.2.2.2.2.1 go).2.2.1
  simp only [dataPort,payload,wr,f.2.1,f.2.2.1]
  rw [(priority {u.arb with refill := ⟨1,(addr a k).extractLsb' 0 12,1,d,3,255,one w⟩}).2.1 idle rfl]
  simp only [writes,cell,enables,sent,location,chosen,one,half,Sector,Way,Lane]
  bv_decide -structures -enums

theorem stalled (a : Addr) (w : Way) (k : Sector) (d : Beat) (u : Cycle) (l : Lane)
    (waits : ¬fire u (control a k u)) (noStore : writes u.arb.store (cell a w l) = false)
    (ne : chosen a ≠ k) : writes (dataPort a w k d u) (cell a w l) = false := by
  have f := accepted a k u
  have closed := f.2.2.2.2.2 waits
  simp only [dataPort,payload,f.2.1,f.2.2.1]
  by_cases hot : u.arb.store.valid = 1
  · rw [(priority {u.arb with refill := ⟨(control a k u).write,(addr a k).extractLsb' 0 12,1,d,3,255,one w⟩}).1 hot]; exact noStore
  have off : u.arb.store.valid = 0 := by bv_decide -structures -enums
  clear waits f closed noStore hot
  simp only [dispatch,RocketFreshViews.arbitrate,writes,cell,enables,location,chosen,one,half,Sector,Half,Way] at *
  bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst

def installed (a : Addr) : Entry := 2#2 ++ a.extractLsb' 12 20

theorem metaWrite (a : Addr) (w : Way) (k : Sector) (u : Cycle) (v : Way) (old : Entry) :
    tagWrite (a.extractLsb' 6 6) v old (metaPort a w k u) =
      if fire u (control a k u) ∧ k = 3 ∧ w = v then installed a else old := by
  have f := accepted a k u
  have pub : (control a k u).publish = 1 ↔ fire u (control a k u) ∧ k = 3 := by
    by_cases go : fire u (control a k u)
    · exact (f.2.2.2.2.1 go).2.2.2.trans ⟨fun h => ⟨go,h⟩, And.right⟩
    · simp [(f.2.2.2.2.2 go).2.2.1,go]
  have tag := f.2.2.2.1
  clear f

  simp only [tagWrite,metaPort,RocketRefillViews.metadata,entry,enables,one,installed,tag,fire,
    Way,Half,Entry] at *
  bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst

theorem resetCounter (u : Cycle) (a : Addr) (n : Byte) (g : Half) :
    let (_,_,count',active',_,_,_,_,_) :=
      grant 1 u.valid 5 0 6 0 u.eReady u.release u.block u.s1 0 a n g u.arb.store.valid
    count' = count 0 ∧ active' = active 0 := by
  simp only [grant,count,active]
  bv_decide -structures -enums

end SailBridge.RocketRefill
