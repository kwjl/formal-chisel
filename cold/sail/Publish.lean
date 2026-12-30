import BREviction
import BoomRefillPath

/-! The private S3 write pins drive the memory of the clocked BOOM
eviction proof. The same word is watched by the generated Sail writes.
A concurrent write on the synchronous read edge is visible to both. -/
noncomputable section
namespace SailBridge.Publish
open NativeSystem BoomFresh
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

-- The prehistory starts at a refill. The probe controller enters
-- request state on the edge just after this prehistory.
structure History where
  memory : Data.Memory
  fill : Data.Writes
  past : List Access
  access : Nat → Access
  first : Eviction.State
  io : Nat → Eviction.Inputs

namespace History
variable (h : History)

def ops : Nat → List Access
  | 0 => h.past
  | t+1 => ops t ++ [h.access t]

def initial := beginAt h.memory h.fill
def pipe (t : Nat) := (h.ops t).foldl step h.initial
def ram (t : Nat) := Data.tick (h.pipe t).image (h.pipe t).s4

-- Neither the initial contents of this port nor the sequence of write
-- enables, way masks, selectors or payloads is a second free history.
def beginProbe := { h.first with ram := h.ram 0 }
def bus (t : Nat) := { h.io t with write := (h.pipe t).s3 }
def block := Eviction.run h.beginProbe h.bus
def out := Eviction.output h.beginProbe h.bus
def payload (n : Nat) := (h.out n).auto_out_c_bits_data

theorem advance (t : Nat) : h.pipe (t+1) = step (h.pipe t) (h.access t) := by
  rw [pipe,ops,List.foldl_append]
  rfl

theorem shared (t : Nat) : (h.block t).ram = h.ram t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Data.tick (h.block t).ram (h.pipe t).s3 = _
    rw [ih]
    unfold ram
    rw [h.advance,shifted]
    rfl

theorem sampled (t : Nat) : (h.block (t+1)).ram = (h.pipe t).latestRam := by
  change Data.tick (h.block t).ram (h.pipe t).s3 = _
  rw [h.shared]
  rfl

end History

-- These are local residency, alignment and store control conditions on
-- the interval ending before the invalidation attempt.
structure Resident (h : History) (l : Line) (n : Nat) : Prop where
  low : l.addr.extractLsb' 32 8 = 0
  before : ∀ u ∈ h.past, Cycle l u
  during : ∀ t, t < n → Cycle l (h.access t)

structure Request (h : History) (l : Line) (n : Nat) : Prop where
  address : h.first.p.req_address = BoomRefill.lineBase l
  started : Probe.cap h.first.p ∧ Probe.dirty h.first.p ∧ h.first.p.state = 7
  mask : h.first.p.way_en = 1#8 <<< l.way
  idle : h.first.w.state = 0 ∧ Probe.well h.first.w
  lock : Probe.locked h.first.c
  running : ∀ t, (h.io t).external.ci.reset = 0
  held : ∀ t, t < n → ¬Probe.revoke (h.block t).p (Eviction.atPins h.beginProbe h.bus t).pi
  invalidating : (Probe.pOut (h.block n).p (Eviction.atPins h.beginProbe h.bus n).pi).io_meta_write_valid = 1

variable {h : History} {l : Line} {n : Nat}

theorem legal (r : Resident h l n) (t : Nat) (le : t ≤ n) :
    ∀ u ∈ h.ops t, Legal l u ∧ Ordinary u := by
  have prefixOf : ∀ u ∈ h.ops t, Cycle l u := by
    induction t with
    | zero => exact r.before
    | succ t ih =>
      intro u mem
      rw [History.ops,List.mem_append,List.mem_singleton] at mem
      rcases mem with past | now
      · exact ih (by omega) u past
      · subst u; exact r.during t le
  intro u mem
  have c := prefixOf u mem
  exact ⟨⟨c.source,fun near => unique _ r.low _ (c.tags near),
    fun yes _ => c.regular yes,c.separate⟩,c.regular⟩

theorem index (l : Line) :
    ((BoomRefill.lineBase l).extractLsb' 6 6 ++
      BitVec.ofNat 2 (BoomRefill.part l).toNat : BitVec 8) = BoomFresh.row l.addr := by
  rw [BitVec.ofNat_toNat]
  dsimp only [BoomRefill.lineBase,BoomRefill.part,BoomFresh.row]
  bv_decide -structures -enums

-- The sample time and the emitted word are conclusions. In particular,
-- there is no assumption of an empty write pipeline on the probe edge.
structure Source (h : History) (l : Line) (s : State) (t send : Nat) (z : State) : Prop where
  delay : t+2 < send
  read : Probe.issued (h.block t).w (Eviction.atPins h.beginProbe h.bus t).wi (BoomRefill.part l)
  issued : Eviction.Sent h.beginProbe h.bus l.way (BoomRefill.part l).toNat send
  sector : h.payload send = (h.pipe t).latestRam l.way (BoomFresh.row l.addr)
  stores : Stores s (h.ops t) z
  current : half l.addr (h.payload send) =
    (h.ops t).foldl (effect l) (half l.addr h.fill.fillData)
  bytes : ∀ i : Nat, i < 8 → z.mem[Memory.baseOf (BoomFresh.base l) + i]? =
    some (Memory.byte (half l.addr (h.payload send)) i)

structure Install (h : History) (l : Line) (s : State) : Prop where
  free : h.fill.store = 0
  active : h.fill.refill = 1
  way : Data.selected h.fill.fillWays l.way = true
  addr : h.fill.fillAddr.extractLsb' 4 8 = BoomFresh.row l.addr
  memory : ∀ i : Nat, i < 8 → s.mem[Memory.baseOf (BoomFresh.base l) + i]? =
    some (Memory.byte (half l.addr h.fill.fillData) i)

variable {s : State}

theorem sent (r : Resident h l n) (p : Request h l n) (rel : Install h l s) :
    Eviction.count h.beginProbe h.bus n = 4 ∧
    ∃ t send z, send < n ∧ Eviction.count h.beginProbe h.bus send = (BoomRefill.part l).toNat ∧
      Source h l s t send z := by
  obtain ⟨four,_,_,all⟩ := Eviction.dirty_response h.beginProbe h.bus l.way
    p.running p.started p.mask p.idle p.lock n p.held p.invalidating
  obtain ⟨send,lt,count,go⟩ := all (BoomRefill.part l).toNat (BoomRefill.part l).isLt
  have complete := go
  obtain ⟨_,_,_,_,_,_,_,t,early,read,value⟩ := go
  change h.payload send = (h.block (t+1)).ram l.way
    (h.first.p.req_address.extractLsb' 6 6 ++ BitVec.ofNat 2 (BoomRefill.part l).toNat) at value
  rw [p.address,index,h.sampled] at value
  rw [BitVec.ofNat_toNat] at read
  obtain ⟨good,word⟩ := installed l h.memory h.fill rel.free rel.active rel.way rel.addr
  have initial : Bytes l h.initial s := by
    intro i hi
    unfold History.initial
    rw [word]
    exact rel.memory i hi
  have ok := legal r t (by omega)
  obtain ⟨z,events,_,bytes⟩ := writes l h.initial (h.ops t) s good initial ok
  have newest := (trace l h.initial (h.ops t) good (fun u m => (ok u m).1)).2
  change readWord l (h.pipe t).latestRam =
    (h.ops t).foldl (effect l) (readWord l (beginAt h.memory h.fill).latestRam) at newest
  rw [word] at newest
  refine ⟨four,t,send,z,lt,count,early,read,complete,value,events,?_,?_⟩
  · rw [value]
    exact newest
  · rw [value]
    exact bytes

-- After the sample, an access to this word has to be invalid,
-- blocked, or nacked. Other addresses are still free to write.
def Sealed (h : History) (l : Line) (t n : Nat) :=
  ∀ i, t ≤ i → i < n →
    let u := h.access i
    same l u.q.addr → u.valid = 0 ∨ u.blocked = 1 ∨ u.nack = 1

theorem Source.complete {t send : Nat} {z : State} (src : Source h l s t send z)
    (rel : Install h l s) (r : Resident h l n) (lt : send < n)
    (sealedWord : Sealed h l t n) :
    ∃ final, Stores s (h.ops n) final ∧
      half l.addr (h.payload send) =
        (h.ops n).foldl (effect l) (half l.addr h.fill.fillData) ∧
      ∀ b : Nat, b < 8 → final.mem[Memory.baseOf (BoomFresh.base l) + b]? =
        some (Memory.byte (half l.addr (h.payload send)) b) := by
  have stop (i : Nat) (after : t ≤ i) (before : i < n) (v : Word) :
      effect l v (h.access i) = v := by
    unfold effect
    split
    next yes =>
      let u := h.access i
      have near : sameSet l u.q.addr := by
        have a : same l u.q.addr := yes.2
        unfold sameSet; unfold same at a
        bv_decide
      have c := r.during i before
      have normal := c.source yes.1 near
      obtain ⟨valid,_,_,ready,ack⟩ := (enabled u normal (c.regular yes.1).1).mp yes.1
      rcases sealedWord i after before yes.2 with off | block | reject
      · rw [off] at valid; contradiction
      · rw [block] at ready; contradiction
      · rw [reject] at ack; contradiction
    next => rfl
  have carried (m : Nat) (after : t ≤ m) (before : m ≤ n) :
      half l.addr (h.payload send) =
        (h.ops m).foldl (effect l) (half l.addr h.fill.fillData) := by
    induction after with
    | refl => exact src.current
    | @step k low ih =>
      rw [History.ops,List.foldl_append,List.foldl_cons,List.foldl_nil,stop k low before]
      exact ih (by omega)
  obtain ⟨good,word⟩ := installed l h.memory h.fill rel.free rel.active rel.way rel.addr
  have initial : Bytes l h.initial s := by
    intro i hi
    unfold History.initial
    rw [word]
    exact rel.memory i hi
  have ok := legal r n (Nat.le_refl _)
  obtain ⟨final,stores,_,bytes⟩ := writes l h.initial (h.ops n) s good initial ok
  have value := carried n (by have := src.delay; omega) (Nat.le_refl _)
  refine ⟨final,stores,value,?_⟩
  intro b hb
  rw [bytes b hb,(trace l h.initial (h.ops n) good (fun u m => (ok u m).1)).2]
  unfold History.initial
  rw [word,value]

end SailBridge.Publish
