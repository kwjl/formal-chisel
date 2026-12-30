import ParallelSail

/-! Instantiate the usable-copy transfer rule with masked data from
the translated ALUs. A publishing clock need not present the specified
architectural AMO value as an input. -/
noncomputable section
namespace SailBridge.Parallel
open AtomOrder Memory Memory.Scalar
open NativeSystem.FabricRTL (Network)
open AtomicWrite (positioned aligned shift merge wide)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Use all four scalar byte masks, including subword stores.
def outgoing (p : AtomStage.Input) (boom : Bool) (packet : Word) :=
  if boom then NativeSystem.Data.storeHW p.addr p.size p.cmd p.data packet
  else AtomicWriteViews.rocket (RVFI.bytes p.size <<< (p.addr.extractLsb' 0 3)) p.cmd
    (p.data.extractLsb' 0 64) packet

theorem narrow (p : AtomStage.Input) (boom : Bool) (packet operand : Word)
    (cmd : p.cmd = 1 ∨ p.cmd = 7) (al : aligned p.addr p.size)
    (pos : positioned p.addr p.size packet operand) :
    outgoing p boom packet = merge p.addr p.size (p.data.extractLsb' 0 64) operand := by
  simp only [outgoing,merge,positioned,aligned,Sequence.aligned,NativeSystem.Data.byteMask,
    NativeSystem.Data.storeHW,AtomicWriteViews.rocket,shift,RVFI.bytes,AtomicWrite.Word] at *
  bv_decide

theorem double (p : AtomStage.Input) (boom : Bool) (packet : Word) (sz : wide p.size) :
    outgoing p boom packet = updateWord p boom packet := by
  have mask : RVFI.bytes p.size <<< (p.addr.extractLsb' 0 3) = AtomicWrite.mask p.addr p.size := by
    simp only [RVFI.bytes,AtomicWrite.mask,wide] at *
    bv_decide
  simp only [outgoing,updateWord,mask]

theorem unlane (a : BitVec 40) (old data : Word) (s : Size) (al : aligned a s) :
    payload (merge a s old data >>> shift a) s = payload data s := by
  rcases sizes s with rfl|rfl|rfl|rfl <;>
    simp only [payload,width,merge,aligned,Sequence.aligned,NativeSystem.Data.byteMask,shift,AtomicWrite.Word] at * <;>
    bv_decide

theorem storeOp : ∀ cmd, AtomStage.kind cmd = .store → cmd = 1 := by decide

variable {z : Network} {c : Chip} {m : RVWMO.RAM} {n x : Nat} {e : Event}

def lane (c : Chip) (n : Nat) (e : Event) (packet : Word) (x : Nat) :=
  let i := c.i n e.hart
  let bus := outgoing i (c.b e.hart) packet
  (payload (bus >>> shift i.addr) e.size).extractLsb' (8 * (x - e.addr.toNat)) 8

theorem physical (p : Ports z c) (mem : e ∈ c.row n) (write : writes e = true)
    (packet : Word) (pos : positioned (c.i n e.hart).addr e.size packet e.operand) (x : Nat) :
    lane c n e packet x = RVWMO.octet (effect e) x := by
  obtain ⟨h,go,rfl⟩ := c.members.mp mem
  let r := c.event n h
  let i := c.i n h
  have al : aligned i.addr i.size := p.aligned _ _ go
  have eq : outgoing i (c.b h) packet = merge i.addr i.size (i.data.extractLsb' 0 64) (value r) := by
    change writes r = true at write
    cases op : r.kind with
    | lr | load => simp [writes,op] at write
    | sc =>
      rw [show value r = r.operand by simp [value,op]]
      exact narrow _ _ _ _ (.inr ((AtomStage.scCommand _).mp op)) al pos
    | store =>
      rw [show value r = r.operand by simp [value,op]]
      exact narrow _ _ _ _ (.inl (storeOp _ op)) al pos
    | amo f =>
      have issued : r ∈ c.issued (n+1) :=
        by rw [Chip.issued]; exact List.mem_append_right _ (c.members.mpr ⟨h,go,rfl⟩)
      have ok := (shape p (e := r) (n := n) (c.members.mpr ⟨h,go,rfl⟩)).1
      simp only [well,op,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
      rw [double i _ _ ok.1.1]
      exact masked p issued op packet pos
  change (payload (outgoing i (c.b h) packet >>> shift i.addr) i.size).extractLsb' _ _ = _
  rw [eq,unlane _ _ _ _ al]
  rfl

-- The copy and mux relations can be instantiated with storage,
-- bypasses or in-flight bytes. Only selected locations need be usable.
structure Physical (c : Chip) (m : RVWMO.RAM) where
  Loc : Type
  cell : Nat → Loc → Nat → Option Byte
  packet : Nat → Nat → Word
  initial : ∀ l x v, cell 0 l x = some v → v = m x
  transfer : ∀ n l x v, cell (n+1) l x = some v →
    ((∃ old, cell n old x = some v) ∧ ∀ f ∈ c.row n, RVWMO.covers (effect f) x = false) ∨
    ∃ f ∈ c.row n, RVWMO.covers (effect f) x = true ∧
      positioned (c.i n f.hart).addr f.size (packet n f.hart) f.operand ∧
      v = lane c n f (packet n f.hart) x
  read : ∀ n h, c.Active n h → reads (c.event n h) = true →
    ∀ k, k < width (c.event n h).size →
      ∃ l, cell n l ((c.event n h).addr.toNat + k) =
        some (byte (ReservationNet.word (c.i n h)) k)

def Physical.storage (a : Physical c m) (p : Ports z c) : Storage c m where
  Loc := a.Loc
  cell := a.cell
  initial := a.initial
  transfer := by
    intro n l x v src
    rcases a.transfer n l x v src with copy|⟨f,mem,wr,pos,eq⟩
    · exact .inl copy
    exact .inr ⟨f,mem,wr,eq.trans (physical p mem (Bool.and_eq_true_iff.mp wr).1 _ pos x)⟩
  lane := a.read

theorem checked (a : Physical c m) (p : Ports z c) (exactBytes : Exact c) (n : Nat) :
    check Event.rank m (c.issued n) = true :=
  order p (a.storage p) exactBytes n

end SailBridge.Parallel
