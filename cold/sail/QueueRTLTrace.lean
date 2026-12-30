import QueueRTLArb
import MemoryTrace

/-! Clock induction over all load queue order, observation and success
bits. The remaining LSU state is the environment for this cut. -/
noncomputable section
namespace SailBridge.QueueRTL
open InFlight
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure Pins where
  slots : Id → Slot
  stores : Store
  response : Response
  control : Bus

def Pins.bus (p : Pins) := drive p.control p.stores p.response
abbrev Bank := Id → Cell
def step (q : Bank) (p : Pins) : Bank := fun i => tick i (p.slots i) p.bus (q i)

theorem unfolded (q : Bank) (p : Pins) (i : Id) :
    step q p i = spec i (p.slots i) p.bus (q i) := exactRow ..

-- A new entry cannot inherit a successful response from an old occupant.
-- The two simultaneous response alternatives are retained explicitly.
theorem success (q : Bank) (p : Pins) (i : Id) :
    (step q p i).success = 1 ↔
    bypass i p.bus = true ∨
    (responding i p.bus = true ∧ (p.bus.integer = 1 ∨ p.bus.fp = 1)) ∨
    (responding i p.bus = false ∧ reuse i p.bus = false ∧ (q i).success = 1) := by
  rw [unfolded]
  simp only [spec,Bit]
  bv_decide -structures -enums

def origin (i : Id) (p : Pins) :=
  bypass i p.bus = true ∨
  (responding i p.bus = true ∧ (p.bus.integer = 1 ∨ p.bus.fp = 1))

-- An initially unknown success bit is admissible. Once the row has
-- been dispatched, every surviving success has a last producing edge.
theorem provenance (i : Id) (q : Bank) (xs : List Pins)
    (done : (xs.foldl step q i).success = 1) :
    ((q i).success = 1 ∧ ∀ p ∈ xs, reuse i p.bus = false ∧ responding i p.bus = false ∧ bypass i p.bus = false) ∨
    ∃ before p rest, xs = before ++ p :: rest ∧ origin i p ∧
      ∀ y ∈ rest, reuse i y.bus = false ∧ responding i y.bus = false ∧ bypass i y.bus = false := by
  induction xs generalizing q with
  | nil => exact .inl ⟨done,by simp⟩
  | cons p xs ih =>
    rw [List.foldl_cons] at done
    rcases ih _ done with ⟨live,clean⟩ | ⟨before,y,rest,eq,fromY,noLater⟩
    · by_cases fresh : origin i p
      · exact .inr ⟨[],p,xs,rfl,fresh,clean⟩
      · have keep := ((success q p i).mp live).resolve_left (fun h => fresh (.inl h))
        have old := keep.resolve_left (fun h => fresh (.inr h))
        have absent : bypass i p.bus = false := Bool.eq_false_iff.mpr (fun h => fresh (.inl h))
        exact .inl ⟨old.2.2,by simp only [List.forall_mem_cons]; exact ⟨⟨old.2.1,old.1,absent⟩,clean⟩⟩
    · exact .inr ⟨p :: before,y,rest,by rw [eq,List.cons_append],fromY,noLater⟩

-- The store search uses an address-generation result or a retry.
-- Byte overlap and stale data are derived here for an unforwarded LD.
structure Collision (s : Slot) (u : Store) (x : Cell) : Prop where
  sent : sd u
  live : s.live = 1
  known : s.known = 1
  phys : s.virt = 0
  active : s.executed = 1 ∨ x.success = 1
  older : later s.bound (choice u) = true
  word : s.addr.extractLsb' 3 37 = (0#8 ++ u.address).extractLsb' 3 37
  bytes : s.mask ≠ 0
  raw : s.bypassed = 0

theorem detected (q : Bank) (p : Pins) (i : Id)
    (hit : Collision (p.slots i) p.stores (q i)) : (step q p i).fail = 1 := by
  have st := searched p.stores hit.sent
  have failed : conflict (p.slots i) p.bus (q i) = true := by
    obtain ⟨_,live,known,phys,active,old,word,bytes,raw⟩ := hit
    simp only [conflict,Pins.bus,drive,st,sameLine,stale,Bit,Mask] at *
    bv_decide -structures -enums
  rw [unfolded]
  simp [spec,failed]

theorem sticky (q : Bank) (i : Id) (xs : List Pins)
    (initial : (q i).fail = 1) (same : ∀ y ∈ xs, reuse i y.bus = false) :
    (xs.foldl step q i).fail = 1 := by
  induction xs generalizing q with
  | nil => exact initial
  | cons p xs ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [unfolded]
      simp [spec,same p (.head _),initial]
    · exact fun y h => same y (.tail _ h)

theorem violation (q : Bank) (p : Pins) (i : Id) (xs : List Pins) (next : Id → Slot)
    (hit : Collision (p.slots i) p.stores (q i))
    (same : ∀ y ∈ xs, reuse i y.bus = false) (live : (next i).live = 1) :
    alarm ((p :: xs).foldl step q) next = 1 :=
  alarmed i _ next (sticky _ i xs (detected q p i hit) same) live


def failedRows (q : Bank) (tag : Nat) :=
  if h : tag < 24 then (q ⟨tag,h⟩).fail == 1 else false

-- A conservative projection can discard the marked rows as a silent
-- step. No oracle tells the projection which addresses conflicted.
theorem discard (u : InFlight.Core) (q : Bank) (p : Pins) (i : Id)
    (hit : Collision (p.slots i) p.stores (q i)) :
    let v := cancel u (failedRows (step q p))
    Quiet u v ∧ v.table i.val = none := by
  refine ⟨.discard ..,?_⟩
  simp [cancel,failedRows,i.isLt,detected q p i hit]

-- The completion and writeback pins are outputs. The selected response
-- must still belong to this outstanding request at the memory cut.
theorem complete (q : Bank) (p : Pins) (i : Id)
    (got : allowed i p.bus) (writes : p.response.integer = 1) (clear : safe p.response) :
    (step q p i).success = 1 ∧ delivered p.response = 1 ∧
    data p.response = (selected p.bus).word := by
  obtain ⟨intPin,word,live⟩ :=
    receive i p.control p.stores p.response got writes
  exact ⟨(success q p i).mpr (.inr (.inl ⟨got.1,.inl intPin⟩)),live.mpr clear,word⟩

theorem emit (q : Bank) (p : Pins) (i : Id)
    (got : allowed i p.bus) (writes : p.response.integer = 1) (clear : safe p.response)
    (u : InFlight.Core) (w : BitVec 32) (enc : w &&& 0x707f = 0x3003)
    (lo : MemHW.baseVal (view u) w < 0x4000000000)
    (fits : MemHW.loadAddr (view u) w < 0x4000000000)
    (align : (MemHW.loadAddr (view u) w).extractLsb' 0 3 = 0)
    (known : u.known (Sequence.index (MemHW.loadAddr (view u) w)))
    (belongs : u.table i.val = some
      (Sequence.index (MemHW.loadAddr (view u) w),(selected p.bus).word)) :
    (step q p i).success = 1 ∧ delivered p.response = 1 ∧
    Emit true u (MemHW.loadEventFrom true (view u) u.count w (data p.response)) := by
  obtain ⟨successPin,validPin,word⟩ := complete q p i got writes clear
  refine ⟨successPin,validPin,.load w i.val _ enc lo fits align known ?_⟩
  rwa [word]

-- The load queue index compares only the low five bits. Flipping the
-- generation bit on either DCache response leaves these flops unchanged.
theorem aliases (q : Bank) (p : Pins) (i : Id) :
    let r := p.response
    let changed := {r with hit := {r.hit with tag := r.hit.tag ^^^ 32},
                           refill := {r.refill with tag := r.refill.tag ^^^ 32}}
    step q {p with response := changed} i = step q p i := by
  dsimp only
  rw [unfolded,unfolded]
  simp only [spec,responding,accepted,selected,bypass,losingForward,conflict,sameLine,
    reuse,stale,Pins.bus,drive]
  have tag (h : Bit) (x y : Ptr) :
      low (if h = 1 then x ^^^ 32 else y ^^^ 32) = low (if h = 1 then x else y) := by
    unfold low
    bv_decide
  rw [tag]
  rfl

end SailBridge.QueueRTL
