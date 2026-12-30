import BoomRefillBus
import BRTransit
import BRRefill

/-! From a live manager slot to the receiving MSHR, SRAM, bypasses and
Sail load. Neither the refill value nor the load value is an input
premise. The accepted store order before issue and the ordinary local
store order after installation are separate serialization intervals. -/
noncomputable section
namespace SailBridge.BoomRefill
open NativeSystem FabricRTL BoomFresh
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

-- Time and beat number travel as ghost fields with the actual data.
-- Both FIFO stages use the CIRCT buffer control transition.
structure Packet where
  clock : Nat
  slot : Id
  beat : Refill.K
  denied : BitVec 1
  value : Beat

structure DPort (z : Network) (h : Client) where
  wire : Transit.Route Packet
  launch : ∀ n p, wire.upstream.push n p →
    let s := z.x h n p.slot
    DFire (z.u h n p.slot) ∧ p.clock = n ∧ p.beat = s.beat_q ∧
    p.denied = s.denied_q ∧ p.value = delivered s (z.result n p.slot s.beat_q)

theorem receive {z : Network} {h : Client} (wire : DPort z h) {j : Id}
    {d u : Nat} {k : Refill.K} {v : Beat}
    (pop : wire.wire.downstream.pop u ⟨d,j,k,0,v⟩) :
    d+2 ≤ u ∧ Sent (z.x h d j) (z.u h d j) k ∧
      (z.x h d j).denied_q = 0 ∧ v = delivered (z.x h d j) (z.result d j k) := by
  obtain ⟨n,lt,push⟩ := wire.wire.origin pop
  obtain ⟨fire,stamp,num,ok,data⟩ := wire.launch _ _ push
  change d = n at stamp
  subst d
  change k = (z.x h n j).beat_q at num
  refine ⟨lt,⟨fire,num.symm⟩,ok.symm,?_⟩
  rw [num]
  exact data

def lineBase (l : Line) := l.addr.extractLsb' 6 26 ++ 0#6
def part (l : Line) := l.addr.extractLsb' 4 2
def place (l : Line) := lineBase l + ((part l).setWidth 32 <<< 4)
def key (l : Line) := Cache.sector (place l)
def lane (l : Line) (i : Nat) := l.addr.extractLsb' 3 1 ++ BitVec.ofNat 3 i

theorem location_eq (l : Line) (lo : l.addr.extractLsb' 32 8 = 0) (i : Nat) (hi : i < 8) :
    Memory.baseOf (BoomFresh.base l) + i = location (key l) (lane l i) := by
  have parts : BoomFresh.base l = 0#32 ++ key l ++ l.addr.extractLsb' 3 1 := by
    dsimp only [BoomFresh.base,key,Cache.sector,place,lineBase,part,Sequence.index]
    bv_decide -structures -enums
  unfold Memory.baseOf location lane
  rw [parts]
  have app {m n : Nat} (x : BitVec m) (y : BitVec n) :
      (x ++ y).toNat = x.toNat * 2^n + y.toNat := by
    rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt y.isLt,Nat.shiftLeft_eq]
  simp only [app,BitVec.toNat_ofNat]
  have h : i % 2^3 = i := Nat.mod_eq_of_lt hi
  rw [h]
  omega

theorem lane_eq (l : Line) (v : Beat) (i : Nat) (hi : i < 8) :
    Cache.lane v (lane l i) = Memory.byte (half l.addr v) i := by
  rw [Memory.byte,Memory.Scalar.pick_byte _ _ hi]
  dsimp only [lane,half,Memory.Scalar.pick,Cache.lane]
  bv_decide -structures -enums

abbrev Fill (l : Line) (data : Refill.K → Beat) :=
  Refill.Commit data (lineBase l) (part l) l.way

def write {l : Line} {data : Refill.K → Beat} (f : Fill l data) :=
  Refill.bus f.requests f.s3

-- No stand-alone assumption about fill validity, the S3 conflict,
-- the selected way or which data actually reach the data array.
theorem arbitrate (l : Line) (data : Refill.K → Beat) (f : Fill l data) :
    (write f).store = 0 ∧ (write f).refill = 1 ∧
    Data.selected (write f).fillWays l.way = true ∧
    (write f).fillAddr.extractLsb' 4 8 = row l.addr ∧ (write f).fillData = data (part l) := by
  obtain ⟨v,a,w,d⟩ := (Refill.bank f.line f.i (part l)).2.2.2 f.issuing
  have g := Refill.winner (f.requests 0) (f.requests 1) (f.requests 2) (f.requests 3) _ _ f.accepted
  have choose (j : Refill.K) : (if j = 0 then f.requests 0 else if j = 1 then f.requests 1
      else if j = 2 then f.requests 2 else f.requests 3) = f.requests j := by
    rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by bv_decide with h|h|h|h <;> rw [h] <;> rfl
  rw [choose,f.link] at g
  obtain ⟨free,win⟩ := g v
  have zero (b : BitVec 1) (h : ~~~b = 1) : b = 0 := by bv_decide
  have get := (Refill.captured f.burst (part l)).2 (by omega)
  dsimp only [write,Refill.bus,Refill.combine]
  rw [win,v,a,w,d,f.index,f.sector,get,zero _ free]
  refine ⟨rfl,rfl,f.selected,?_,rfl⟩
  dsimp only [lineBase,part,row]
  bv_decide -structures -enums

-- A successful, observed sector in an actual four-beat refill. The
-- theorem identifies the earlier command despite arbitrary overtaking
-- by other slots. No assumption on the value on D, the line buffer or
-- the data array appears in this interface.
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

structure Request (sys : System) (l : Line) (data : Refill.K → Beat) where
  h : Client
  j : Id
  a : Nat
  d : Nat
  received : Nat
  order : a < d
  issued : ReadRequest (sys.net.u h a j) (part l)
  addr : (sys.net.u h a j).addr = lineBase l
  ram : Cache.InRAM (place l)
  last : ∀ i, a < i → i ≤ d → ¬Fresh (sys.net.u h i j)
  port : DPort sys.net h
  pop : port.wire.downstream.pop received ⟨d,j,part l,0,data (part l)⟩

structure Match (sys : System) (l : Line) (data : Refill.K → Beat)
    (r : Request sys l data) (f : Fill l data) (s : State) (t n : Nat) : Prop where
  times : r.a < t ∧ t < n ∧ n < r.d ∧ r.d+2 ≤ r.received
  issued : Fire (sys.net.u r.h t r.j)
  which : (sys.net.x r.h t r.j).beat_q = part l
  reply : Returned (sys.net.u r.h n r.j)
  firstReply : ∀ i, t < i → i < n → ¬Returned (sys.net.u r.h i r.j)
  executed : serialize sys.l2 t s = .ok () (run sys.l2 s t)
  fresh : (write f).fillData = sys.l2.ram t (key l)
  source : ∀ j, Origin sys.l2 (key l) j t (Cache.lane (write f).fillData j)
  backed : ∀ i : Nat, i < 8 →
    (run sys.l2 s t).mem[Memory.baseOf (BoomFresh.base l) + i]? =
      some (Memory.byte (half l.addr (write f).fillData) i)

theorem fromManager (sys : System) (wire : Coupled sys.net) (slave : Slave sys.l2)
    (l : Line) (lo : l.addr.extractLsb' 32 8 = 0)
    (data : Refill.K → Beat) (r : Request sys l data) (f : Fill l data)
    (s : State) (initial : Mirrors s (key l) (sys.l2.ram 0 (key l))) :
    ∃ t n, Match sys l data r f s t n := by
  obtain ⟨delay,sent,clean,word⟩ := receive r.port r.pop
  have ready : Cache.InRAM ((sys.net.u r.h r.a r.j).addr + ((part l).setWidth 32 <<< 4)) := by
    rw [r.addr]
    exact r.ram
  have active := liveOfLast _ _ _ _ _ _ sent r.order r.issued.1 r.last
  obtain ⟨t,n,loT,mid,hi,fire,beat,reply,prior,value⟩ :=
    observed sys.net sys.l2 rfl wire slave r.h r.j r.a r.d _ r.order r.issued ready active sent clean
  rw [r.addr] at value
  have installed : (write f).fillData = sys.l2.ram t (key l) :=
    (arbitrate l data f).2.2.2.2.trans (word.trans value)
  refine ⟨t,n,⟨⟨loT,mid,hi,delay⟩,fire,beat,reply,prior,serialized _ _ _,installed,?_,?_⟩⟩
  · intro j
    rw [installed]
    exact latest _ _ _ _
  · intro i bounds
    rw [location_eq l lo i bounds,installed,← lane_eq _ _ _ bounds]
    exact mirror _ _ _ initial _ _

-- The load can be preceded by any finite sequence of scalar store
-- effects preserving this residency. The read value is stated directly
-- in terms of the serialized sector, independently of any private data.
open NativeSystem.Load Memory.Scalar in
theorem fromAcquire (sys : System) (wire : Coupled sys.net) (slave : Slave sys.l2)
    (l : Line) (lo : l.addr.extractLsb' 32 8 = 0)
    (data : Refill.K → Beat) (r : Request sys l data) (f : Fill l data)
    (m : Data.Memory) (s : State) (initial : Mirrors s (key l) (sys.l2.ram 0 (key l)))
    (us : List Access) (clocks : ∀ y ∈ us, Cycle l y)
    (u : Access) (i : Control) (normal : u.r.kind = 4) (live : History l u.tags)
    (launched : u.r = launch i) (here : same l u.q.addr)
    (ld : u.q.cmd = 0) (okLoad : aligned u.q)
    (pins : QueueRTL.Pins) (slot : QueueRTL.Id) (q : QueueRTL.Bank)
    (hit : BoomFresh.Returned (us.foldl step (beginAt m (write f))) u pins slot)
    (imm : BitVec 12) (src rd : regidx) :
    ∃ t n, Match sys l data r f s t n ∧
      accepted i u.r ∧ u.r.enable = 1 ∧ u.r.row = row l.addr ∧
      (QueueRTL.step q pins slot).success = 1 ∧ QueueRTL.delivered pins.response = 1 ∧
      ∃ z, Stores (run sys.l2 s t) us z ∧ Bytes l (us.foldl step (beginAt m (write f))) z ∧
        read_ram .Read_plain (.Physaddr (address u)) (width u.q.size) false z =
          .ok (portBytes u.q (us.foldl (effect l) (half l.addr (sys.l2.ram t (key l)))),()) z ∧
        (Maps u z imm src → execute_LOAD imm src rd (u.q.sign == 0) (width u.q.size) z =
          commit rd (QueueRTL.data pins.response) z) := by
  obtain ⟨t,n,info⟩ := fromManager sys wire slave l lo data r f s initial
  obtain ⟨free,valid,way,index,_⟩ := arbitrate l data f
  have h := fromHistory l lo m (write f) free valid way index (run sys.l2 s t) info.backed
    us clocks u i normal live launched here ld okLoad pins slot q hit imm src rd
  refine ⟨t,n,info,?_⟩
  rw [← info.fresh]
  exact h

end SailBridge.BoomRefill
