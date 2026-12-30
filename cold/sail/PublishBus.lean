import Publish
import Concurrent

/-! Derive dirty publication from a successful rival acquisition without
a fair-service hypothesis or a separately predicted L2 write time. -/
noncomputable section
namespace SailBridge.Publish
open NativeSystem FabricRTL BoomRefill
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

-- Between allocation and a delivered D beat every slot retains the
-- line base selected on A. This holds for all memory issue clocks.
theorem address {sys : System} {l : BoomFresh.Line} {data : Refill.K → Beat}
    (r : BoomRefill.Request sys l data) {t : Nat} (lo : r.a < t) (hi : t ≤ r.d) :
    (sys.net.x r.h t r.j).base_q = lineBase l := by
  obtain ⟨_,sent,_⟩ := receive r.port r.pop
  have live := liveOfLast _ _ _ _ _ _ sent r.order r.issued.1 r.last
  have tr := scheduled sys.net r.h r.j
  induction lo with
  | refl =>
    rw [tr.clock,← r.addr]
    exact ((seek_step _ _ (lineBase l) _ (tr.legal _) (tr.run _)).1 r.issued).1
  | @step t lt ih =>
    rw [tr.clock,((frame _ _ (tr.legal t)).1 (live t lt (by omega))).1]
    exact ih (by omega)

theorem full (s : Slot) (v : Beat) (wr : s.write_op_q = 1) :
    let w := outgoing s (v,0xffff)
    w.2.1 = v ∧ w.2.2.1 = 0xffff ∧ w.2.2.2.1 = sectorAddress s := by
  unfold outgoing sectorAddress sectorHW
  bv_decide

-- A fire on another slot for the same line rules out an unfinished
-- dirty sector. The payload cell must have survived until its own fire.
theorem drain (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi)
    (h : Client) (i j : Id) (ne : i ≠ j)
    (base : BitVec 32) (k : BitVec 2) (c t : Nat) (order : c < t)
    (dirty : Dirty (z.x h c i) (z.u h c i) base k)
    (ram : Cache.InRAM (base + (k.setWidth 32 <<< 4)))
    (issue : Fire (z.u h t j)) (same : (z.x h t j).base_q = base) :
    ∃ w, c < w ∧ w < t ∧ Fire (z.u h w i) ∧ Cache.Store (x.c w) ∧
       (x.c w).addr = base + (k.setWidth 32 <<< 4) ∧ (x.c w).mask = 0xffff ∧
       (x.c w).writeData = (z.u h c i).data ∧
       x.ram (w+1) (Cache.sector (x.c w).addr) = (z.u h c i).data := by
  have tr := scheduled z h i
  have law (n : Nat) := dirty_step _ _ base k (z.cell n i k) (tr.legal n) (tr.run n)
  let held (n : Nat) := Writing (z.x h n i) base k ∧ z.cell n i k = ((z.u h c i).data,0xffff)
  let send (n : Nat) := Fire (z.u h n i) ∧ (z.x h n i).beat_q = k
  have start : held (c+1) := by
    unfold held
    rw [tr.clock,z.cellClock h]
    exact (law c).1 dirty
  have advance (n : Nat) (_ : c+1 ≤ n) (_ : n < t) (p : held n) (no : ¬(held n ∧ send n)) :
      held (n+1) := by
    obtain ⟨wr,hold⟩ := ((law n).2 p.1).2 (fun e => no ⟨p,e⟩)
    unfold held
    rw [tr.clock,z.cellClock h,hold]
    exact ⟨wr,p.2⟩
  have finish : ¬held t := by
    intro p
    have early := ((scheduled z h j).legal t).2.1 issue.1 issue.2.2
    have sep := exclusion z h i j ne t
    simp [Safe,Early,early,p.1.1,p.1.2.2.2.2.1,same] at sep
    exact ((law t).2 p.1).1 sep
  obtain ⟨w,lo,hi,⟨wr,cell⟩,fire,beat⟩ :=
    event_before order held (fun n => held n ∧ send n) start advance finish
  obtain ⟨value,bytes,loc⟩ := z.out h w i fire
  rw [bus] at value bytes loc
  have eq := And.intro ((x.link w).writeData.symm.trans value)
    (And.intro ((x.link w).mask.trans bytes) ((x.link w).addr.trans loc))
  rw [beat,cell] at eq
  obtain ⟨d,m,b⟩ := full _ (z.u h c i).data wr.2.2.1
  obtain ⟨data,mask,addr⟩ := eq
  rw [d] at data
  rw [m] at mask
  rw [b,beat_address,wr.1,beat] at addr
  have command := z.command h w i fire
  rw [bus] at command
  have v : (x.port w).valid := command.1
  have ready : (x.port w).ready := command.2.1
  simp [(x.link w).ready] at ready
  have valid : (x.c w).valid = 1 := by simp [(x.link w).valid, v, ready.2]
  have lookup := Cache.access (x.c w) ((x.cache w).present (Cache.index (x.c w).addr))
    ((x.cache w).line (Cache.index (x.c w).addr))
  have nz : (x.c w).mask ≠ 0 := by simp [mask]
  have store : Cache.Store (x.c w) := by
    apply lookup.2.2.1.mpr
    exact ⟨by simp [(x.link w).reset,x.run],lookup.1.mpr ⟨valid, by rw [addr]; exact ram, .inl nz⟩,ready.1,nz⟩
  refine ⟨w,lo,hi,fire,store,addr,mask,data,?_⟩
  rw [x.ramStep,Cache.commit,if_pos ⟨store,rfl⟩,mask,Cache.merge_full,data]

-- A live transaction cannot start taking data/probes again once
-- it has passed the issue gate. This is the slot's actual transition.
theorem staysLate (s : Slot) (p : Pins) (legal : Legal s p) (run : p.reset = 0)
    (active : s.state_q ≠ 0) (late : ¬Early s) : ¬Early (tick s p) := by
  unfold Legal at legal
  unfold Early at late
  unfold Early tick slotHW
  slot_decide

variable {sys : System} {l : BoomFresh.Line} {data : Refill.K → Beat}

theorem releaseFirst (r : BoomRefill.Request sys l data) (i : Id) (ne : i ≠ r.j)
    {c t : Nat} (before : c < r.d)
    (dirty : Dirty (sys.net.x r.h c i) (sys.net.u r.h c i) (lineBase l) (part l))
    (lo : r.a < t) (issue : Fire (sys.net.u r.h t r.j)) : c < t := by
  apply Nat.lt_of_not_ge
  intro order
  have tr := scheduled sys.net r.h r.j
  have phase := (tr.legal t).2.1 issue.1 issue.2.2
  obtain ⟨_,sent,_⟩ := receive r.port r.pop
  have live := liveOfLast _ _ _ _ _ _ sent r.order r.issued.1 r.last
  have late (n : Nat) (after : t ≤ n) (bound : n ≤ r.d) :
      ¬Early (sys.net.x r.h n r.j) := by
    induction after with
    | refl => simp [Early,phase]
    | @step m le ih =>
      rw [tr.clock]
      exact staysLate _ _ (tr.legal m) (tr.run m) (live m (Nat.lt_of_lt_of_le lo le) (by omega)) (ih (by omega))
  have release := scheduled sys.net r.h i
  have held : Writing (sys.net.x r.h (c+1) i) (lineBase l) (part l) := by
    rw [release.clock]
    exact ((dirty_step _ _ _ _ (sys.net.cell c i (part l)) (release.legal c)
      (release.run c)).1 dirty).1
  have active := ((dirty_step _ _ (lineBase l) (part l) (sys.net.cell (c+1) i (part l))
    (release.legal (c+1)) (release.run (c+1))).2 held).1
  have conflict := exclusion sys.net r.h i r.j ne (c+1)
  have here := address r (t := c+1) (by omega) before
  have busy := live (c+1) (by omega) before
  simp [Safe,held.1,held.2.2.2.2.1,here,late (c+1) (by omega) before] at conflict
  exact conflict.elim active busy

-- Source and global time travel with C in the same FIFO as the payload.
-- The packet contains no predicted memory contents.
structure Packet where
  localClock : Nat
  addr : BitVec 32
  op : BitVec 3
  size : BitVec 4
  value : Beat

structure CPort (h : History) where
  offset : Nat
  path : Transit.Route Packet
  launch : ∀ t p, path.upstream.push t p →
    let o := h.out p.localClock
    t = offset + p.localClock ∧ p.addr = o.auto_out_c_bits_address ∧
    p.op = o.auto_out_c_bits_opcode ∧ p.size = o.auto_out_c_bits_size ∧ p.value = h.payload p.localClock

def packet (p : Pins) (send : Nat) : Packet := ⟨send,p.addr,p.op,p.sz,p.data⟩

-- A selected ingress slot. For a burst continuation the collection
-- phase has to identify the base and beat of the partial transaction.
def selected (v : Slot) (p : Pins) (k : Refill.K) :=
  p.take = 1 ∧ p.clean_reply = 0 ∧ p.chosen_entry = 1 ∧ p.is_c = 1 ∧ p.enables = 0xffff ∧
    ((p.continuation = 0 ∧ p.atomic = 0 ∧ k = 0) ∨
     (p.continuation = 1 ∧ v.base_q = p.addr ∧ v.write_op_q = 1 ∧ v.atomic_op_q = 0 ∧
       v.last_q = 3 ∧ v.beat_q = k))

variable {h : History} {n t send : Nat} {s z : State}

theorem receiveC (port : CPort h) (req : Request h l n) (src : Source h l s t send z)
    (p : Pins) (v : Slot) {c : Nat}
    (pop : port.path.downstream.pop c (packet p send)) (pick : selected v p (part l)) :
    port.offset + send + 2 ≤ c ∧ Dirty v p (lineBase l) (part l) ∧ p.data = h.payload send := by
  obtain ⟨launch,early,push⟩ := port.path.origin pop
  obtain ⟨clock,addr,op,sz,value⟩ := port.launch _ _ push
  change launch = port.offset + send at clock
  obtain ⟨_,_,op',sz',_,_,base,_⟩ := src.issued
  have loc : p.addr = lineBase l := by
    have eq : p.addr = h.first.p.req_address.extractLsb' 6 26 ++ 0#6 := addr.trans base
    rw [eq,req.address]
    unfold lineBase
    bv_decide -structures
  refine ⟨clock ▸ early,⟨pick.1,pick.2.1,pick.2.2.1,pick.2.2.2.1,pick.2.2.2.2.1,?_⟩,value⟩
  rcases pick.2.2.2.2.2 with ⟨first,atomic,zero⟩|⟨next,base,more⟩
  · have typ : p.op = 5 := op.trans op'
    exact .inl ⟨first,loc,by rw [typ]; rfl,atomic,sz.trans sz',zero⟩
  · exact .inr ⟨next,base.trans loc,more⟩

-- One read of the watched sector, possibly into a different way.
-- Only the order of the C acceptance and successful D transfer is
-- supplied. The store and load issue clocks are derived.
structure Arrival (port : CPort h) (r : BoomRefill.Request sys l data)
    (send c : Nat) (i : Id) : Prop where
  pop : port.path.downstream.pop c (packet (sys.net.u r.h c i) send)
  ingress : selected (sys.net.x r.h c i) (sys.net.u r.h c i) (part l)
  remote : sys.net.trace.src c ≠ r.h
  other : i ≠ r.j
  earlier : c < r.d

-- If a later writer touches this byte, recover the last one. If not,
-- the remote refill carries the byte from the private store sequence.
def byteHistory (sys : System) (l : BoomFresh.Line) (w u : Nat)
    (z : State) (v : Beat) :=
  ∀ b : Nat, b < 8 →
    let addr := Memory.baseOf (BoomFresh.base l) + b
    let j := lane l b
    z.mem[addr]? = some (Cache.lane v j) ∨
      ∃ k, w < k ∧ k < u ∧ touched (sys.l2.c k) (key l) j ∧
        (∀ m, k < m → m < u → ¬touched (sys.l2.c m) (key l) j) ∧
        Cache.lane v j = Cache.lane (sys.l2.c k).writeData j

-- The two memory states are different executions. z is the original
-- grant followed by the private stores. run is the global sequence of
-- accepted physical commands up to publication of the selected sector.
structure Published (sys : System) (l : BoomFresh.Line) (s z : State)
    (w u : Nat) (v reply : Beat) : Prop where
  written : Cache.Store (sys.l2.c w)
  address : (sys.l2.c w).addr = place l
  mask : (sys.l2.c w).mask = 0xffff
  data : (sys.l2.c w).writeData = v
  backed : sys.l2.ram (w+1) (key l) = v
  executed : serialize sys.l2 (w+1) s = .ok () (run sys.l2 s (w+1))
  privateBytes : ∀ b : Nat, b < 8 →
    let addr := Memory.baseOf (BoomFresh.base l) + b
    (run sys.l2 s (w+1)).mem[addr]? = z.mem[addr]?
  change : ∀ j, Concurrent.Changed sys.l2 (key l) j (w+1) u
    (Cache.lane v j) (Cache.lane reply j)
  last : byteHistory sys l w u z reply

theorem publish {old : State} {port : CPort h}
    {other : Data.Way} {reply : Refill.K → Beat}
    {y : BoomRefill.Request sys {l with way := other} reply}
    {q : Fill {l with way := other} reply} {u b c : Nat} {i : Id}
    (low : l.addr.extractLsb' 32 8 = 0) (req : Request h l n)
    (src : Source h l old t send z) (event : Arrival port y send c i)
    (read : Match sys {l with way := other} reply y q s u b)
    (init : Mirrors s (key l) (sys.l2.ram 0 (key l))) :
    ∃ w, port.offset + send + 2 ≤ c ∧ c < w ∧ w < u ∧
      Fire (sys.net.u y.h w i) ∧
      Published sys l s z w u (h.payload send) (BoomRefill.write q).fillData := by
  obtain ⟨lag,dirty,payload⟩ := receiveC port req src _ _ event.pop event.ingress
  have after := releaseFirst y i event.other event.earlier dirty read.times.1 read.issued
  have loc : (sys.net.x y.h u y.j).base_q = lineBase l :=
    address y read.times.1 (Nat.le_of_lt (Nat.lt_trans read.times.2.1 read.times.2.2.1))
  obtain ⟨w,lo,hi,fire,store,whereAt,mask,data,ram⟩ :=
    drain sys.net sys.l2 rfl y.h i y.j event.other (lineBase l) (part l) c u after dirty
      y.ram read.issued loc
  rw [whereAt,payload] at ram
  have ram' : sys.l2.ram (w+1) (key l) = h.payload send := ram
  have changes (j : Lane) := Concurrent.interval sys.l2 (key l) j hi
  have endValue : (BoomRefill.write q).fillData = sys.l2.ram u (key l) := read.fresh
  simp only [ram',← endValue] at changes
  refine ⟨w,lag,lo,hi,fire,store,whereAt,mask,data.trans payload,ram',serialized _ _ _,?_,changes,?_⟩
  · intro d hd
    dsimp only
    rw [src.bytes d hd,location_eq l low d hd,mirror _ _ _ init,ram',lane_eq _ _ _ hd]
  · intro d hd
    dsimp only
    rcases changes (lane l d) with ⟨_,eq⟩ | last
    · left
      rw [src.bytes d hd,eq,lane_eq _ _ _ hd]
    · exact .inr last

-- Both matching issues, the outgoing read and the manager write are
-- recovered. There is no predicted returned data, local store value,
-- memory-issue schedule, fair-service bound or clean interval.
theorem handoff {other : Data.Way} {reply : Refill.K → Beat}
    (wire : Coupled sys.net) {schedule : Nat → Option AXI.Memory.ID}
    (device : External.Wired sys.l2 schedule)
    (x : Concurrent.Acquisition sys l data) (p : Fill l data)
    (port : CPort h) (installed : h.fill = BoomRefill.write p)
    (past : x.received ≤ port.offset) (resident : Resident h l n) (req : Request h l n)
    (y : Concurrent.Acquisition sys {l with way := other} reply)
    (q : Fill {l with way := other} reply)
    (receipt : ∀ send, send < n → Eviction.count h.beginProbe h.bus send = (part l).toNat →
      Eviction.Sent h.beginProbe h.bus l.way (part l).toNat send →
      ∃ c i, Arrival port y.toRequest send c i ∧ sys.net.trace.src c = x.h)
    (init : Mirrors s (key l) (sys.l2.ram 0 (key l))) :
    ∃ r a t send z c i w u b,
      Match sys l data x.toRequest p s r a ∧
      Source h l (run sys.l2 s r) t send z ∧ send < n ∧
      Arrival port y.toRequest send c i ∧ x.h ≠ y.h ∧
      Match sys {l with way := other} reply y.toRequest q s u b ∧
      r < x.d ∧ x.d < y.a ∧ x.d < port.offset + t ∧ t+2 < send ∧
      port.offset + send + 2 ≤ c ∧ c < w ∧ w < u ∧ u < y.d ∧
      Published sys l s z w u (h.payload send) (BoomRefill.write q).fillData := by
  obtain ⟨r,a,old⟩ := External.install sys wire device l resident.low data x.toRequest p s init
  obtain ⟨u,b,new⟩ := External.install sys wire device {l with way := other} resident.low reply y.toRequest q s init
  have ready : Install h l (run sys.l2 s r) := by
    obtain ⟨free,on,sel,which,_⟩ := arbitrate l data p
    refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [installed]
    · exact free
    · exact on
    · exact sel
    · exact which
    · exact old.backed
  obtain ⟨_,t,send,z,lt,num,src⟩ := sent resident req ready
  obtain ⟨c,i,event,client⟩ := receipt send lt num src.issued
  obtain ⟨w,travel,early,mid,_,pub⟩ := publish resident.low req src event new init
  have ne : x.h ≠ y.h := client ▸ event.remote
  have first : r < x.d := Nat.lt_trans old.times.2.1 old.times.2.2.1
  have last : u < y.d := Nat.lt_trans new.times.2.1 new.times.2.2.1
  have sample : x.d < port.offset + t := by
    have : x.d+2 ≤ x.received := old.times.2.2.2
    omega
  have gap := src.delay
  have separate := Concurrent.before x y rfl ne (by omega)
  exact ⟨r,a,t,send,z,c,i,w,u,b,old,src,lt,event,ne,new,first,separate,sample,gap,
    travel,early,mid,last,pub⟩

-- Only the observed 64-bit half must be clear. Writes to the other
-- half of the same physical sector are allowed on any intervening edge.
def Unchanged (sys : System) (l : BoomFresh.Line) (w u : Nat) :=
  ∀ k, w < k → k < u → ∀ b, b < 8 → ¬touched (sys.l2.c k) (key l) (lane l b)

theorem Published.visible {v reply : Beat} {w u : Nat}
    (p : Published sys l s z w u v reply) (quiet : Unchanged sys l w u) :
    BoomFresh.half l.addr reply = BoomFresh.half l.addr v := by
  have bytes (b : Nat) (hi : b < 8) :
      Memory.byte (BoomFresh.half l.addr reply) b = Memory.byte (BoomFresh.half l.addr v) b := by
    rw [← lane_eq l reply b hi, ← lane_eq l v b hi]
    rcases p.change (lane l b) with ⟨_,eq⟩ | ⟨k,lo,stop,yes,_⟩
    · exact eq
    · exact False.elim (quiet k lo stop b hi yes)
  have combine (a b : BitVec 64) (eq : ∀ i, i < 8 → Memory.byte a i = Memory.byte b i) :
      a = b := by
    have h0 := eq 0 (by decide)
    have h1 := eq 1 (by decide)
    have h2 := eq 2 (by decide)
    have h3 := eq 3 (by decide)
    have h4 := eq 4 (by decide)
    have h5 := eq 5 (by decide)
    have h6 := eq 6 (by decide)
    have h7 := eq 7 (by decide)
    clear eq
    unfold Memory.byte at *
    bv_decide
  exact combine _ _ bytes

-- Continue the receiving half of handoff through its private stores
-- and a successful queue hit. Both store sequences are reflected in
-- the argument of the generated Sail RAM read.
open BoomFresh NativeSystem.Load Memory.Scalar LeanRV64D LeanRV64D.Functions
  Sail.ConcurrencyInterfaceV1 in
theorem Published.load {old : State} {other : Data.Way} {reply : Refill.K → Beat}
    {y : BoomRefill.Request sys {l with way := other} reply}
    {q : Fill {l with way := other} reply} {w u b : Nat}
    (pub : Published sys l s z w u (h.payload send) (BoomRefill.write q).fillData)
    (src : Source h l old t send z)
    (read : Match sys {l with way := other} reply y q s u b)
    (quiet : Unchanged sys l w u) (low : l.addr.extractLsb' 32 8 = 0)
    (m : Data.Memory) (us : List Access)
    (clocks : ∀ v ∈ us, Cycle {l with way := other} v)
    (x : Access) (i : Control) (normal : x.r.kind = 4)
    (live : BoomFresh.History {l with way := other} x.tags)
    (launched : x.r = launch i) (here : same {l with way := other} x.q.addr)
    (ld : x.q.cmd = 0) (okLoad : aligned x.q)
    (pins : QueueRTL.Pins) (slot : QueueRTL.Id) (bank : QueueRTL.Bank)
    (hit : BoomFresh.Returned (us.foldl step (beginAt m (BoomRefill.write q))) x pins slot)
    (imm : BitVec 12) (rs rd : regidx) :
    (QueueRTL.step bank pins slot).success = 1 ∧ QueueRTL.delivered pins.response = 1 ∧
    ∃ final, Stores (run sys.l2 s u) us final ∧
      read_ram .Read_plain (.Physaddr (BoomFresh.address x)) (width x.q.size) false final =
        .ok (portBytes x.q (us.foldl (effect {l with way := other})
          ((h.ops t).foldl (effect l) (half l.addr h.fill.fillData))),()) final ∧
      (Maps x final imm rs → execute_LOAD imm rs rd (x.q.sign == 0) (width x.q.size) final =
        commit rd (QueueRTL.data pins.response) final) := by
  obtain ⟨free,valid,way,index,_⟩ := arbitrate {l with way := other} reply q
  obtain ⟨_,_,_,ok,del,final,stores,_,ram,execute⟩ :=
    fromHistory {l with way := other} low m (BoomRefill.write q) free valid way index
      (run sys.l2 s u) read.backed us clocks x i normal live launched here ld okLoad
      pins slot bank hit imm rs rd
  refine ⟨ok,del,final,stores,?_,execute⟩
  rw [← src.current, ← pub.visible quiet]
  exact ram

end SailBridge.Publish
