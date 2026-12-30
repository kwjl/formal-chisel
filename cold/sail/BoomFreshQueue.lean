import BoomFreshTrace
import QueueRTLTrace
import LoadPort
import ByteMerge

/-! Per-word simulation of ordinary store histories into generated Sail
RAM actions. An aligned returning cache hit on that word is consumed by
the linked BOOM queue and can execute the corresponding Sail load. -/
noncomputable section
namespace SailBridge.BoomFresh
open NativeSystem.Load LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Memory.Scalar
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def base (l : Line) := Sequence.index (l.addr.zeroExtend 64)
def address (u : Access) := u.q.addr.zeroExtend 64

def Bytes (l : Line) (p : Pipe) (s : State) :=
  ∀ i : Nat, i < 8 → s.mem[Memory.baseOf (base l) + i]? =
    some (Memory.byte (readWord l p.latestRam) i)

def Ordinary (u : Access) :=
  u.pins.2.1 = 1 → u.q.cmd = 1 ∧ aligned u.q

def storeAt (u : Access) := write_ram .Write_plain (.Physaddr (address u))
  (width u.q.size) (payload u.payload u.q.size) ()

inductive Stores : State → List Access → State → Prop
  | nil (s) : Stores s [] s
  | idle {s t u us} (no : u.pins.2.1 ≠ 1) (later : Stores s us t) : Stores s (u :: us) t
  | write {s t z u us} (yes : u.pins.2.1 = 1) (done : storeAt u s = .ok true z)
      (later : Stores z us t) : Stores s (u :: us) t

theorem key (l : Line) (u : Access) :
    base l = Sequence.index (address u) ↔ same l u.q.addr := by
  dsimp only [base,address,Sequence.index,same]
  bv_decide -structures -enums

private theorem alignment (u : Access) (ok : aligned u.q) :
    Sequence.aligned (address u) u.q.size = true := by
  simp only [Sequence.aligned,address,aligned] at *
  bv_decide -structures -enums

-- The backing state of every other address is arbitrary. During the
-- history, even a store elsewhere executes on the Sail side.
theorem preserved (l : Line) (p : Pipe) (u : Access) (s : State)
    (ok : Good l p) (legal : Legal l u) (rel : Bytes l p s) (ord : Ordinary u)
    (yes : u.pins.2.1 = 1) :
    ∃ z, storeAt u s = .ok true z ∧ Bytes l (step p u) z := by
  obtain ⟨_,align⟩ := ord yes
  refine ⟨_,Memory.Scalar.write s (address u) u.payload u.q.size,?_⟩
  intro i hi
  have lim := fits _ _ (alignment u align)
  rw [contents,Memory.Scalar.split,(progress _ _ _ ok legal).2]
  by_cases atWord : base l = Sequence.index (address u)
  · rw [effect,if_pos (And.intro yes ((key l u).mp atWord))]
    have eq : ∀ (v d a : Word) (n : BitVec 2),
        BoomFresh.merge v d a n = Memory.Scalar.merge v d a n := by
      intro v d a n
      unfold BoomFresh.merge Memory.Scalar.merge BoomFresh.lane Sequence.lane
      rfl
    rw [eq,merged _ _ _ _ i hi]
    have prev := rel i hi
    rw [atWord] at prev ⊢
    have here : (Memory.baseOf (Sequence.index (address u)) + off (address u) ≤
        Memory.baseOf (Sequence.index (address u)) + i ∧
        Memory.baseOf (Sequence.index (address u)) + i <
          Memory.baseOf (Sequence.index (address u)) + off (address u) + width u.q.size) ↔
        (off (address u) ≤ i ∧ i < off (address u) + width u.q.size) := by omega
    simp only [address] at here prev ⊢
    simp only [here,Nat.add_sub_add_left,prev]
    split <;> rfl
  · have apart := Memory.separated _ _ atWord i hi
    rw [if_neg (by omega),effect,if_neg (fun h => atWord ((key l u).mpr h.2))]
    exact rel i hi

theorem writes (l : Line) (p : Pipe) (us : List Access) (s : State)
    (ok : Good l p) (rel : Bytes l p s) (valid : ∀ u ∈ us, Legal l u ∧ Ordinary u) :
    ∃ t, Stores s us t ∧ Good l (us.foldl step p) ∧ Bytes l (us.foldl step p) t := by
  induction us generalizing p s with
  | nil => exact ⟨s,.nil _,ok,rel⟩
  | cons u us ih =>
    obtain ⟨legal,ord⟩ := valid u (.head _)
    obtain ⟨next,v⟩ := progress l p u ok legal
    have tail := fun y h => valid y (.tail _ h)
    by_cases active : u.pins.2.1 = 1
    · obtain ⟨z,done,mem⟩ := preserved l p u s ok legal rel ord active
      obtain ⟨t,h,k,r⟩ := ih _ z next mem tail
      exact ⟨t,.write active done h,k,r⟩
    · have mem : Bytes l (step p u) s := by
        intro i hi; rw [v,effect,if_neg (fun h => active h.1)]; exact rel i hi
      obtain ⟨t,h,k,r⟩ := ih _ s next mem tail
      exact ⟨t,.idle active h,k,r⟩

-- The translated response mux must actually choose the fast response.
-- There is no hypothesis equating the queue output to an ISA operand.
structure Returned (p : Pipe) (u : Access) (pins : QueueRTL.Pins) (slot : QueueRTL.Id) : Prop where
  valid : (output p u).1 = 1
  hit : pins.response.hit = ⟨(output p u).1,1,0,(output p u).2.1,(output p u).2.2⟩
  integer : pins.response.integer = 1
  safe : QueueRTL.safe pins.response
  tag : QueueRTL.low u.q.ldq = QueueRTL.idx slot

theorem consume (p : Pipe) (u : Access) (pins : QueueRTL.Pins) (slot : QueueRTL.Id)
    (q : QueueRTL.Bank) (hit : Returned p u pins slot) :
    (QueueRTL.step q pins slot).success = 1 ∧ QueueRTL.delivered pins.response = 1 ∧
    QueueRTL.data pins.response = (output p u).2.2 := by
  have tag := (format_full u.r u.gate _ _ hit.valid).2.2.2.1
  have tag' : (output p u).2.1 = u.q.ldq := tag
  have ok : QueueRTL.allowed slot pins.bus := by
    simp [QueueRTL.allowed,QueueRTL.responding,QueueRTL.accepted,QueueRTL.selected,
      QueueRTL.Pins.bus,QueueRTL.drive,hit.hit,hit.valid,tag',hit.tag]
  obtain ⟨set,active,eq⟩ := QueueRTL.complete q pins slot ok hit.integer hit.safe
  refine ⟨set,active,eq.trans ?_⟩
  simp [QueueRTL.selected,QueueRTL.Pins.bus,QueueRTL.drive,hit.hit,hit.valid]

-- For every width, produce the Sail RAM load from the cells related by
-- the induction. Each lane is read at its actual byte offset.
theorem backing (p : Pipe) (l : Line) (u : Access) (s : State)
    (rel : Bytes l p s) (here : same l u.q.addr) (ok : aligned u.q) :
    read_ram .Read_plain (.Physaddr (address u)) (width u.q.size) false s =
      .ok (portBytes u.q (readWord l p.latestRam),()) s := by
  let value := readWord l p.latestRam
  let n := u.q.size
  let a := address u
  have eq : portBytes u.q value =
      payload (RVFI.extend (value >>> Sequence.lane a) n true) n := by
    have off : a.extractLsb' 0 3 = u.q.addr.extractLsb' 0 3 := by
      unfold a address; bv_decide -structures -enums
    unfold portBytes Sequence.lane
    rw [off]
    change payload _ n = _
    have narrow (d : Word) (size : BitVec 2) : payload d size =
        payload (RVFI.extend d size true) size := by
      rcases sizes size with rfl|rfl|rfl|rfl <;> simp [payload,RVFI.extend,width] <;> bv_decide -structures -enums
    exact narrow _ _
  rw [eq]
  apply ram
  intro j hi
  have len := fits _ _ (alignment _ ok)
  have h : off a + j < 8 := by dsimp [a] at *; omega
  have selected := rel _ h
  rw [(key _ _).mpr here] at selected
  rw [Memory.Scalar.shifted value a n j hi (alignment _ ok), Memory.Scalar.split, Nat.add_assoc]
  exact selected

-- The routing condition quantifies over arbitrary values and states.
-- Physical reads and writes, including every overlapping subword, are
-- calculated in this theorem. The caller still supplies address mapping.
def Maps (u : Access) (s : State) (imm : BitVec 12) (src : regidx) :=
  ∀ (v : BitVec (8 * width u.q.size)) t,
    read_ram .Read_plain (.Physaddr (address u)) (width u.q.size) false s = .ok (v,()) t →
      vmem_read src (sign_extend (m := 64) imm) (width u.q.size) (.Load .Data)
        false false false s = .ok (.Ok v) t

theorem execute (l : Line) (p : Pipe) (us : List Access) (s : State)
    (ok : Good l p) (rel : Bytes l p s) (valid : ∀ y ∈ us, Legal l y ∧ Ordinary y)
    (u : Access) (i : Control) (normal : u.r.kind = 4) (live : resident l u.tags)
    (launched : u.r = launch i) (here : same l u.q.addr)
    (ld : u.q.cmd = 0) (okLoad : aligned u.q)
    (pins : QueueRTL.Pins) (slot : QueueRTL.Id) (q : QueueRTL.Bank)
    (hit : Returned (us.foldl step p) u pins slot)
    (imm : BitVec 12) (src rd : regidx) :
    accepted i u.r ∧ u.r.enable = 1 ∧ u.r.row = row l.addr ∧
    (QueueRTL.step q pins slot).success = 1 ∧ QueueRTL.delivered pins.response = 1 ∧
    ∃ t, Stores s us t ∧ Bytes l (us.foldl step p) t ∧
      read_ram .Read_plain (.Physaddr (address u)) (width u.q.size) false t =
        .ok (portBytes u.q (us.foldl (effect l) (readWord l p.latestRam)),()) t ∧
      (Maps u t imm src → execute_LOAD imm src rd (u.q.sign == 0) (width u.q.size) t =
        commit rd (QueueRTL.data pins.response) t) := by
  let f := us.foldl step p
  obtain ⟨t,stores,good,bytes⟩ := writes l p us s ok rel valid
  obtain ⟨accept,en,idx,_,_⟩ := loaded l f u i good normal live launched here ld okLoad hit.valid
  obtain ⟨done,deliver,data⟩ := consume _ _ _ _ q hit
  have mem := backing f l u t bytes here okLoad
  refine ⟨accept,en,idx,done,deliver,t,stores,bytes,?_,?_⟩
  · rw [← (trace l p us ok (fun y h => (valid y h).1)).2]
    exact mem
  · intro map
    rw [data]
    apply boom_execute _ _ _ _ hit.valid (.inl ld) okLoad
    have eq := fresh l f u good normal here live
    rw [eq]
    exact map _ _ mem


-- The metadata proof supplies the way, and the refill supplies initial
-- data. Structural conditions on operations never prescribe any result.
structure Cycle (l : Line) (u : Access) : Prop where
  regular : Ordinary u
  source : u.pins.2.1 = 1 → sameSet l u.q.addr → u.r.kind = 4
  tags : sameSet l u.q.addr → History l u.tags
  separate : u.pins.2.1 ≠ 1 → u.refill = 1 → NativeSystem.Data.selected u.fillWays l.way = true →
    u.fillAddr.extractLsb' 4 8 ≠ row l.addr

theorem fromHistory (l : Line) (lo : l.addr.extractLsb' 32 8 = 0)
    (m : NativeSystem.Data.Memory) (w : NativeSystem.Data.Writes)
    (idleStore : w.store = 0) (valid : w.refill = 1)
    (way : NativeSystem.Data.selected w.fillWays l.way = true)
    (which : w.fillAddr.extractLsb' 4 8 = row l.addr)
    (s : State) (backed : ∀ i : Nat, i < 8 → s.mem[Memory.baseOf (base l) + i]? =
      some (Memory.byte (half l.addr w.fillData) i))
    (us : List Access) (clocks : ∀ y ∈ us, Cycle l y)
    (u : Access) (i : Control) (normal : u.r.kind = 4) (live : History l u.tags)
    (launched : u.r = launch i) (here : same l u.q.addr)
    (ld : u.q.cmd = 0) (okLoad : aligned u.q)
    (pins : QueueRTL.Pins) (slot : QueueRTL.Id) (q : QueueRTL.Bank)
    (hit : Returned (us.foldl step (beginAt m w)) u pins slot)
    (imm : BitVec 12) (src rd : regidx) :
    accepted i u.r ∧ u.r.enable = 1 ∧ u.r.row = row l.addr ∧
    (QueueRTL.step q pins slot).success = 1 ∧ QueueRTL.delivered pins.response = 1 ∧
    ∃ t, Stores s us t ∧ Bytes l (us.foldl step (beginAt m w)) t ∧
      read_ram .Read_plain (.Physaddr (address u)) (width u.q.size) false t =
        .ok (portBytes u.q (us.foldl (effect l) (half l.addr w.fillData)),()) t ∧
      (Maps u t imm src → execute_LOAD imm src rd (u.q.sign == 0) (width u.q.size) t =
        commit rd (QueueRTL.data pins.response) t) := by
  obtain ⟨ok,word⟩ := installed l m w idleStore valid way which
  have bytes : Bytes l (beginAt m w) s := by
    intro j hj
    rw [word]; exact backed j hj
  have legal : ∀ y ∈ us, Legal l y ∧ Ordinary y := by
    intro y hy
    have c := clocks y hy
    exact ⟨⟨c.source,fun h => unique _ lo _ (c.tags h),fun yes _ => c.regular yes,c.separate⟩,c.regular⟩
  have done := execute l (beginAt m w) us s ok bytes legal u i normal (unique _ lo _ live)
    launched here ld okLoad pins slot q hit imm src rd
  rw [word] at done
  exact done

end SailBridge.BoomFresh
