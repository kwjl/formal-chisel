import ExternalRead
import BRGlobal

/-! One shared clock for the private permission and sector histories.
No grant order, recall time, fair-service bound or payload is supplied
by the consumer of the theorem. -/
noncomputable section
namespace SailBridge.Concurrent
open NativeSystem FabricRTL FabricRTL.GrantOrder BoomRefill
open LeanRV64D

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem admitted (p : Pins) (r : Router) (k : BitVec 2) (ok : ReadRequest p k)
    (acq : p.op = 6) : Directory.installs (allocation r p) := by
  unfold ReadRequest Fresh at ok
  unfold Directory.installs allocation Ports.installHW
  slot_decide

variable {sys : System} {l : BoomFresh.Line} {data : Refill.K → Beat}

-- ReadRequest also permits an uncached Get. Here the selected A winner
-- and opcode are taken at the allocation clock of the same slot.
structure Acquisition (sys : System) (l : BoomFresh.Line) (data : Refill.K → Beat)
    extends Request sys l data where
  client : sys.net.trace.src a = h
  block : (sys.net.u h a j).op = 6

theorem delivery (x : Acquisition sys l data) :
    Delivered sys.net x.h x.j x.a x.d (lineBase l) := by
  obtain ⟨_,sent,_⟩ := receive x.port x.pop
  exact ⟨⟨x.client,congrArg line x.addr,x.issued.1,admitted _ _ _ x.issued x.block⟩,
    ⟨x.order,liveOfLast _ _ _ _ _ _ sent x.order x.issued.1 x.last⟩,sent.1⟩

-- A partially delivered response is sufficient. The exclusion continues
-- through every following cycle in which the grant is outstanding.
theorem exclusion (x : Acquisition sys l data)
    {c other : Global.Cache (lineBase l)} {g : Client}
    (localPath : Global.Links sys.net x.h c)
    (remote : Global.Links sys.net g other) (ne : x.h ≠ g)
    {t : Nat} (after : x.d ≤ t) (live : InFlight sys.net x.h x.j x.a t) :
    ¬Global.Links.Claim sys.net g other t ∧
    ¬Private.insert (other.event t) (lineBase l) ∧
    ∀ m, ¬(other.unit m).busy (lineBase l) t := by
  have yes : Global.Links.Claim sys.net x.h c t :=
    .inr (.inr ⟨x.a,x.j,x.d,delivery x,after,live⟩)
  obtain ⟨no,idle,_⟩ := Global.competing localPath remote ne yes
  exact ⟨fun second => ne (Global.coherence localPath remote yes second),no,idle⟩

def Changed (z : Cache.Trace) (k : Key) (j : Lane) (a b : Nat) (old new : Byte) :=
  ((∀ i, a ≤ i → i < b → ¬touched (z.c i) k j) ∧ new = old) ∨
  ∃ i, a ≤ i ∧ i < b ∧ touched (z.c i) k j ∧
     (∀ r, i < r → r < b → ¬touched (z.c r) k j) ∧ new = Cache.lane (z.c i).writeData j

theorem interval (z : Cache.Trace) (k : Key) (j : Lane) {a b : Nat} (order : a ≤ b) :
    Changed z k j a b (Cache.lane (z.ram a k) j) (Cache.lane (z.ram b k) j) := by
  induction order with
  | refl => exact .inl ⟨fun _ _ _ => by omega,rfl⟩
  | @step b _ ih =>
    rw [z.ramStep, BoomRefill.update]
    split
    next h => exact .inr ⟨b,by omega,by omega,h,fun _ _ _ => by omega,rfl⟩
    next h =>
      rcases ih with ⟨quiet,eq⟩|⟨i,lo,hi,yes,quiet,eq⟩
      · refine .inl ⟨?_,eq⟩
        intro n start stop
        by_cases q : n = b
        · subst n; exact h
        exact quiet n start (by omega)
      · refine .inr ⟨i,lo,by omega,yes,?_,eq⟩
        intro n start stop
        by_cases q : n = b
        · subst n; exact h
        exact quiet n start (by omega)

variable {more : Refill.K → Beat} {l' : BoomFresh.Line}

-- Different offsets in a sector and different local way selections.
def sameSector (l l' : BoomFresh.Line) := l.addr.extractLsb' 4 36 = l'.addr.extractLsb' 4 36

theorem sectorEq (same : sameSector l l') :
    lineBase l = lineBase l' ∧ key l = key l' ∧
    l.addr.extractLsb' 32 8 = l'.addr.extractLsb' 32 8 := by
  have h : ∀ a b : BitVec 40, a.extractLsb' 4 36 = b.extractLsb' 4 36 →
      a.extractLsb' 6 26 = b.extractLsb' 6 26 ∧ a.extractLsb' 4 2 = b.extractLsb' 4 2 ∧
      a.extractLsb' 32 8 = b.extractLsb' 32 8 := by
    intro a b h
    bv_decide
  obtain ⟨lineEq,partEq,hi⟩ := h _ _ same
  unfold key place lineBase part
  rw [lineEq,partEq,hi]
  simp

theorem onLine (y : Acquisition sys l' more) (same : sameSector l l') :
    Delivered sys.net y.h y.j y.a y.d (lineBase l) := by
  rw [(sectorEq same).1]
  exact delivery y

theorem before (x : Acquisition sys l data) (y : Acquisition sys l' more) (same : sameSector l l')
    (ne : x.h ≠ y.h) (order : x.d < y.d) : x.d < y.a := by
  rcases Nat.lt_trichotomy x.a y.a with early|same|late
  · exact (delivery x).before (onLine y same).issued early
  · exact False.elim (ne (x.client.symm.trans ((congrArg sys.net.trace.src same).trans y.client)))
  have := (onLine y same).before (delivery x).issued late
  have := x.order
  omega

-- The intervening requester f can be a third hart. Derive an actual
-- tag sample, the old hart's revocation and byte agreement at BOTH
-- serialized read clocks, with every intervening masked write allowed.
theorem handoff (wire : Coupled sys.net)
    {schedule : Nat → Option AXI.Memory.ID} (device : External.Wired sys.l2 schedule)
    (x : Acquisition sys l data) (y : Acquisition sys l' more) (same : sameSector l l')
    (ne : x.h ≠ y.h) (order : x.d < y.d) {c : Global.Cache (lineBase l)}
    (path : Global.Links sys.net x.h c)
    (low : l.addr.extractLsb' 32 8 = 0) (p : Fill l data) (q : Fill l' more)
    (s : State) (init : Mirrors s (key l) (sys.l2.ram 0 (key l))) :
    (∃ r b i f n, x.d < r ∧ r < n ∧ n < b ∧ b < y.d ∧ x.h ≠ f ∧
      Issued sys.net f i r (lineBase l) ∧ Recalled sys.net x.h i b (lineBase l) ∧
      Nonempty (Global.Sampling c n) ∧
      ∀ t, b ≤ t → InFlight sys.net f i r t → ¬Global.Links.Claim sys.net x.h c t) ∧
    ∃ t u a b, Match sys l data x.toRequest p s t a ∧ Match sys l' more y.toRequest q s u b ∧
      t < x.d ∧ x.d < y.a ∧ y.a < u ∧
      ∀ j, Changed sys.l2 (key l) j t u (Cache.lane (BoomRefill.write p).fillData j)
        (Cache.lane (BoomRefill.write q).fillData j) := by
  have slave := External.slave sys.net sys.l2 rfl wire device
  obtain ⟨r,b,i,f,start,lt,stop,other,req,busy,ack⟩ :=
    crossing (delivery x) (onLine y same) ne order
  obtain ⟨n,lo,hi,sample⟩ := path.sampled req busy ack
  refine ⟨⟨r,b,i,f,n,start,lo,hi,stop,other,req,ack,sample,
    fun _ after active => path.recalled other req active lt after ack⟩,?_⟩
  obtain ⟨t,a,old⟩ := fromManager sys wire slave l low data x.toRequest p s init
  obtain ⟨_,keys,hiBits⟩ := sectorEq same
  rw [hiBits] at low
  rw [keys] at init
  obtain ⟨u,b,new⟩ := fromManager sys wire slave l' low more y.toRequest q s init
  have first : t < x.d := Nat.lt_trans old.times.2.1 old.times.2.2.1
  have mid := before x y same ne order
  have last : y.a < u := new.times.1
  refine ⟨t,u,a,b,old,new,first,mid,last,?_⟩
  intro j
  rw [old.fresh,new.fresh,← keys]
  exact interval _ _ _ (by omega)


-- The second hart can now perform a scalar load. Its Sail state is
-- built from shared writes up to the second issue edge, followed by
-- this cache's resident private store history.
open BoomFresh NativeSystem.Load Memory.Scalar LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 in
theorem load (wire : Coupled sys.net)
    {schedule : Nat → Option AXI.Memory.ID} (device : External.Wired sys.l2 schedule)
    (x : Acquisition sys l data) (y : Acquisition sys l' more) (sector : sameSector l l')
    (ne : x.h ≠ y.h) (order : x.d < y.d) {c : Global.Cache (lineBase l)}
    (path : Global.Links sys.net x.h c)
    (low : l.addr.extractLsb' 32 8 = 0) (p : Fill l data) (q : Fill l' more)
    (s : State) (init : Mirrors s (key l) (sys.l2.ram 0 (key l)))
    (m : Data.Memory) (us : List Access) (clocks : ∀ y ∈ us, Cycle l' y)
    (u : Access) (i : Control) (normal : u.r.kind = 4) (live : History l' u.tags)
    (launched : u.r = launch i) (here : same l' u.q.addr)
    (ld : u.q.cmd = 0) (okLoad : aligned u.q)
    (pins : QueueRTL.Pins) (slot : QueueRTL.Id) (bank : QueueRTL.Bank)
    (hit : BoomFresh.Returned (us.foldl step (beginAt m (BoomRefill.write q))) u pins slot)
    (imm : BitVec 12) (src rd : regidx) :
    (∃ n, x.d < n ∧ n < y.d ∧ Nonempty (Global.Sampling c n)) ∧
    ∃ t v a b, Match sys l data x.toRequest p s t a ∧ Match sys l' more y.toRequest q s v b ∧
      t < v ∧
      (∀ j, Changed sys.l2 (key l) j t v (Cache.lane (BoomRefill.write p).fillData j)
        (Cache.lane (BoomRefill.write q).fillData j)) ∧
      (QueueRTL.step bank pins slot).success = 1 ∧ QueueRTL.delivered pins.response = 1 ∧
      ∃ z, Stores (run sys.l2 s v) us z ∧
        read_ram .Read_plain (.Physaddr (address u)) (width u.q.size) false z =
          .ok (portBytes u.q (us.foldl (effect l') (half l'.addr (sys.l2.ram v (key l)))),()) z ∧
        (Maps u z imm src → execute_LOAD imm src rd (u.q.sign == 0) (width u.q.size) z =
          commit rd (QueueRTL.data pins.response) z) := by
  obtain ⟨⟨_,_,_,_,n,h₀,h₁,h₂,h₃,_,_,_,sample,_⟩,t,v,a,b,old,new,first,mid,last,changes⟩ :=
    handoff wire device x y sector ne order path low p q s init
  have small := (sectorEq sector).2.2.symm.trans low
  obtain ⟨free,valid,way,index,_⟩ := arbitrate l' more q
  obtain ⟨_,_,_,ok,del,z,stores,_,read,execute⟩ :=
    fromHistory l' small m (BoomRefill.write q) free valid way index (run sys.l2 s v) new.backed
      us clocks u i normal live launched here ld okLoad pins slot bank hit imm src rd
  rw [new.fresh,← (sectorEq sector).2.1] at read
  exact ⟨⟨n,Nat.lt_trans h₀ h₁,Nat.lt_trans h₂ h₃,sample⟩,t,v,a,b,old,new,Nat.lt_trans first (Nat.lt_trans mid last),
    changes,ok,del,z,stores,read,execute⟩

end SailBridge.Concurrent
