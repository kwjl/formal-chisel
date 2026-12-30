import RVFI
import RVFIOrder
import ClockControl

/-! Independent reconstruction of a post-reset interval of tile clocks.
The input has no RVFI events, program image, expected answers or Sail state.
Each C header carries cycle number and live masks. A mask bit must be
consumed exactly once, in increasing port order, before the next header. -/
namespace SailBridge.ClockReplay
open RVFI
set_option maxRecDepth 8192

structure Entry where
  born : Nat
  pc : Nat
  inst : Nat
  dst : Nat
  ld : Nat
  st : Nat
  li : Nat
  si : Nat

structure Access where
  owner : Nat
  addr : Nat
  size : Nat
  data : Nat

structure Report where
  event : Event
  cycle : Nat
  receipt : Option Delivery
  deriving DecidableEq

structure Ledger where
  cycle : Nat := 24
  rob : Array (Option Entry) := Array.replicate 128 none
  rf : Array (Option Nat) := Array.replicate 100 none
  prev : Option (Nat × Nat) := none
  count : BitVec 64 := 0
  history : List Report := []
  source : Array (Option Delivery) := Array.replicate 100 none

structure Frame where
  state : Ledger
  hw : Clock := {mask := 0}
  mask : Nat := 0
  transfers : Bool := false
  commits : Nat := 0
  dispatch : Nat := 0
  writes : Nat := 0
  head : Option Nat := none
  loads : Array (Option Access) := Array.replicate 24 none
  stores : Array (Option Access) := Array.replicate 24 none
  s1 : Option (Nat × Nat) := none

def consume (mask port : Nat) : Option Nat := do
  guard (port < 5 && mask % (2^(port+1)) == 2^port)
  return mask - 2^port

theorem consume_live {mask port left : Nat} (ok : consume mask port = some left) :
    port < 5 ∧ mask % (2^(port+1)) = 2^port ∧ left = mask - 2^port := by
  simp [consume,guard] at ok
  split at ok <;> simp_all <;> contradiction

def complete (f : Frame) : Bool :=
  f.commits == 0 && f.writes == 0 && f.dispatch == 0 && (f.state.cycle == 24 || f.transfers)

def order (f : Frame) := RVFIOrder.dut 0 (BitVec.ofNat 3 f.mask) f.state.count

def tick (boom : Bool) (f : Frame) (c r d w exc : Nat) (pins : List Nat) : Option Frame := do
  guard (complete f && c == f.state.cycle + 1 && exc == 0)
  if boom then guard (r < 8 && d < 8 && w < 32)
  else guard (r < 2 && d == 0 && w ≤ r)
  let hw ← if boom then boomClock f.hw c d w pins else rocketClock f.hw w pins
  guard (hw.mask == r)
  let q := {f.state with cycle := c, count := (order f).2.2.2, prev := f.s1}
  return {state := q, hw, mask := hw.mask, commits := hw.mask, head := hw.head,
          dispatch := d, writes := w}

-- Look up the origin of the actual register value. On BOOM, any
-- intervening allocation or write to that physical tag breaks the link.
def receipt (f : Frame) (port rd value : Nat) : Option Delivery := do
  match f.head with
  | none =>
    let r ← f.hw.cache
    guard (r.ptr == 2 * rd && r.value == value)
    return ⟨r,0,rd,f.state.cycle⟩
  | some row =>
    let id := 4*row+port
    let x ← f.state.rob[id]!
    guard (x.dst < 100)
    let t ← f.state.source[x.dst]!
    guard (t.owner == id && t.dst == x.dst && t.input.ptr == x.li &&
           t.input.value == value && x.born < t.cycle && t.cycle+2 < f.state.cycle)
    return t

-- All event fields except the modular order are determined by raw
-- register and queue observations. The independent ISA check later
-- validates the effective address, extension, value and branch target.
def publish (f : Frame) (port pc inst rd value ld st addr size data : Nat) : Option Frame := do
  let left ← consume f.commits port
  guard (pc < 2^40 && inst < 2^32 && rd < 32 && value < 2^64 &&
         ld + st ≤ 1 && addr < 2^40 && size < 4 && data < 2^64)
  let word := BitVec.ofNat 32 inst
  guard ((ld == 1) == (inst % 128 == 3) && (st == 1) == (inst % 128 == 35))
  if ld + st == 1 then
    guard (size == (word.extractLsb' 12 2).toNat && (ld == 0 || rd != 0))
  let (a,b,c,_) := order f
  let rank := if port == 0 then a else if port == 1 then b else c
  let n := BitVec.ofNat 2 size
  let v := BitVec.ofNat 64 value
  let e : Event := ⟨rank.toNat,(BitVec.ofNat 40 pc).signExtend 64,word,BitVec.ofNat 5 rd,
    if rd == 0 then 0 else v, if ld+st == 0 then 0 else (BitVec.ofNat 40 addr).signExtend 64,
    if ld == 1 then bytes n else 0, if st == 1 then bytes n else 0,
    if ld == 1 then extend v n true else 0,
    if st == 1 then extend (BitVec.ofNat 64 data) n true else 0⟩
  let src ← if ld == 1 then (receipt f port rd value).map some else pure none
  let report := Report.mk e f.state.cycle src
  return {f with commits := left, state := {f.state with history := report :: f.state.history}}

def record (f : Frame) (load : Bool) (i id addr size data : Nat) : Option Frame := do
  let table := if load then f.loads else f.stores
  guard (f.commits == f.mask && f.mask != 0 && i < 24 && id < 128 &&
    addr < 2^40 && size < 4 && data < 2^64 && table[i]!.isNone)
  let updated := table.set! i (some ⟨id,addr,size,data⟩)
  return if load then {f with loads := updated} else {f with stores := updated}

def retire (f : Frame) (port row tag rd ld st : Nat) : Option Frame := do
  guard (port < 3 && row < 32 && f.head.getD row == row)
  let id := 4*row + port
  let x ← f.state.rob[id]!
  guard (x.dst == tag && x.ld == ld && x.st == st)
  let result ← if rd == 0 then some 0 else do
    guard (tag < 100)
    f.state.rf[tag]!
  let q ← if ld == 1 then f.loads[x.li % 32]! else if st == 1 then f.stores[x.si]!
          else some (⟨id,0,0,0⟩ : Access)
  guard (q.owner == id)
  let z ← publish f port x.pc x.inst rd result ld st q.addr q.size q.data
  return {z with head := some row, state := {z.state with rob := z.state.rob.set! id none}}

def write (f : Frame) (port tag value : Nat) : Option Frame := do
  guard (f.commits == 0 && tag < 100 && value < 2^64)
  let left ← consume f.writes port
  let src := if port == 0 then f.hw.bus.write else none
  if port == 0 then
    let t ← src
    guard (t.dst == tag && t.input.value == value)
  let table := f.state.source.set! tag src
  return {f with writes := left, state := {f.state with rf := f.state.rf.set! tag (some value), source := table}}

def allocate (f : Frame) (lane id pc inst tag ld st li si : Nat) : Option Frame := do
  guard (f.commits == 0 && f.writes == 0 && id < 128 && id % 4 == lane &&
    f.hw.tail == some (id / 4) &&
    (tag < 100 || tag == 128) && pc < 2^40 && inst < 2^32 && ld+st ≤ 1 && li < 64 && li % 32 < 24 && si < 24)
  let left ← consume f.dispatch lane
  let rob := f.state.rob.set! id (some ⟨f.state.cycle,pc,inst,tag,ld,st,li,si⟩)
  -- The sentinel 128 is outside the physical file. Physical zero is a
  -- normal destination, unlike architectural x0.
  let rf := if tag == 128 then f.state.rf else f.state.rf.set! tag none
  let source := if tag == 128 then f.state.source else f.state.source.set! tag none
  return {f with dispatch := left, state := {f.state with rob,rf,source}}

def rocket (f : Frame) (pc inst wx mem addr size response wa value : Nat) : Option Frame := do
  guard (wx < 2 && mem < 2 && response == mem*wx)
  let wb ← f.hw.wb
  guard (wb.pc.toNat == pc && wb.insn.toNat == inst && wb.write.toNat == wx && wb.mem.toNat == mem)
  let rd := if wx == 1 then inst / 128 % 32 else 0
  guard (if rd == 0 then f.writes == 0 else
    f.writes == 1 && wa + rd == 31 && f.hw.port == some (wa,value))
  let data ← if mem == 1 && wx == 0 then do
    let (p,v) ← f.state.prev
    guard (p == pc)
    pure v
  else pure 0
  publish {f with writes := 0} 0 pc inst rd value (mem*wx) (mem*(1-wx)) addr size data

def line (boom : Bool) (f : Frame) (text : String) : Option Frame := do
  let name :: args := text.splitOn " " | none
  let xs ← args.mapM String.toNat?
  match name, xs, boom with
  | "C", c::r::d::w::exc::pins, _ => tick boom f c r d w exc pins
  | "T", c::mask::_, _ => do
    guard (f.state.cycle == c && c > 24 && !f.transfers && mask < 16)
    return {f with transfers := true}
  | "W", [i,p,v], true => write f i p v
  | "D", [j,k,p,w,t,l,s,a,b], true => allocate f j k p w t l s a b
  | "L", [i,k,a,n], true => record f true i k a n 0
  | "S", [i,k,a,n,v], true => record f false i k a n v
  | "B", [i,h,p,r,l,s], true => retire f i h p r l s
  | "R", [pc,w,x,m,a,n,r,j,v], false => rocket f pc w x m a n r j v
  | "M", [pc,v], false => do
    guard (f.state.cycle > 24 && f.s1.isNone && pc < 2^40 && v < 2^64)
    return {f with s1 := some (pc,v)}
  | _,_,_ => none

def observe (boom : Bool) (text : String) : Option (List Report) := do
  let f ← (text.splitOn "\n").foldlM (line boom) {state := {}}
  guard (complete f && f.state.cycle > 24)
  return f.state.history.reverse

def replay (boom : Bool) (text : String) : Option (List Event) :=
  (observe boom text).map (List.map Report.event)

end SailBridge.ClockReplay
