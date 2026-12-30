import BoomFreshViews
import Load
import Permission

/-! A resident word of BOOM's eight-way DCache. Compose the linked LSU
operand, masked S3 ALU, data SRAM and store bypasses. Inputs describe
ordinary S2 operations and the concurrent refill at their S3 write edge. -/
noncomputable section
namespace SailBridge.BoomFresh
open NativeSystem Data Load
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

abbrev Addr := BitVec 40
abbrev Word := BitVec 64
abbrev Bit := BitVec 1
abbrev Tags := BitVec 176

structure Line where
  addr : Addr
  way : Way

def matchesTag (t : Tags) (a : Addr) (k : Way) :=
  let v := Permission.cell t k
  v.extractLsb' 20 2 != 0 && (0#8 ++ v.extractLsb' 0 20) == a.extractLsb' 12 28

-- Unique residency is about the tag RAM contents. No assumption about
-- which bank was selected, the SRAM word, or the response value.
def resident (l : Line) (tags : Tags) :=
  ∀ k, matchesTag tags l.addr k = true ↔ k = l.way

structure Access where
  r : Start
  tags : Tags
  replay : BitVec 8
  wb : BitVec 8
  miss : BitVec 8
  blocked : Bit
  valid : Bit
  nack : Bit
  nackHit : Bit
  victim : Bit
  sc : Bit
  reservation : Bit
  payload : Word
  other : Bit
  retry : Word
  earlier : Word
  refill : Bit
  fillWays : BitVec 8
  fillAddr : BitVec 12
  fillData : Beat

def Access.q (u : Access) := u.r.q
def Access.meta (u : Access) :=
  Permission.lookupHW u.tags u.q.addr u.r.kind u.replay u.wb u.miss

def Access.pins (u : Access) :=
  Permission.gatesHW u.meta.1 u.r.kind u.meta.2.2 u.q.cmd u.blocked u.valid
    0 u.nack u.r.send u.nackHit u.victim

def Access.gate (u : Access) : Gate :=
  ⟨u.valid,u.pins.1,u.nackHit,u.victim,u.sc,u.reservation⟩

abbrev same (l : Line) (a : Addr) := a.extractLsb' 3 37 = l.addr.extractLsb' 3 37
def sameSet (l : Line) (a : Addr) := a.extractLsb' 6 6 = l.addr.extractLsb' 6 6

private theorem mask (w : BitVec 8) (k : Way) (h : ∀ j, Permission.selected w j = true ↔ j = k) :
    w = 1#8 <<< k := by
  have a := h 0; have b := h 1; have c := h 2; have d := h 3
  have e := h 4; have f := h 5; have g := h 6; have i := h 7
  clear h
  dsimp only [Permission.selected,Way] at *
  bv_decide -structures -fixedInt -enums -embeddedConstraintSubst -andFlattening

theorem chooses (l : Line) (u : Access) (normal : u.r.kind = 4)
    (here : same l u.q.addr) (live : resident l u.tags) :
    u.meta.1 = 1#8 <<< l.way := by
  have tag : u.q.addr.extractLsb' 12 28 = l.addr.extractLsb' 12 28 := by
    unfold same at here; bv_decide
  apply mask
  intro j
  have eq := (Permission.lookup u.tags u.q.addr u.r.kind j u.replay u.wb u.miss (.inr normal)).2.1
  rw [Access.meta,eq,tag]
  exact live j

theorem addressed (l : Line) (u : Access) (normal : u.r.kind = 4)
    (held : sameSet l u.q.addr → resident l u.tags) :
    selected u.meta.1 l.way = true ∧ u.q.addr.extractLsb' 3 9 = l.addr.extractLsb' 3 9 ↔
    same l u.q.addr := by
  by_cases close : sameSet l u.q.addr
  · have tag := ((held close) l.way).mpr rfl
    have eq := (Permission.lookup u.tags u.q.addr u.r.kind l.way u.replay u.wb u.miss (.inr normal)).2.1
    have sel (w : BitVec 8) (k : Way) : selected w k = Permission.selected w k := by
      unfold selected Permission.selected
      bv_decide
    rw [sel]
    rw [Access.meta,eq]
    unfold matchesTag at tag
    unfold same
    bv_decide -structures -enums
  · unfold same sameSet at *
    bv_decide -structures -enums

def lane (a : Word) := a.extractLsb' 0 3 ++ 0#3
def merge (v d a : Word) (n : BitVec 2) :=
  (v &&& ~~~(RVFI.extend (-1) n true <<< lane a)) ||| (RVFI.extend d n true <<< lane a)

-- At byte offset one, a crossed data bit converts a store of 1 to a
-- store of 0. Translate both tiles, with the very same LSU.
theorem crossed :
    let v := BoomFreshViews.replicate 0 0 1 0 1
    (BoomFreshViews.request v &&& byteMask 1 0) = 256 ∧
    (BoomFreshViews.broken v &&& byteMask 1 0) = 0 := by decide

-- The data queue operand goes into S1 on the accepted store and into S2
-- on the following edge regardless of what the new arbiter is doing.
def operand (u : Access) :=
  let data := BoomFreshViews.request (BoomFreshViews.replicate 0 0 1 u.q.size u.payload)
  let x := BoomFreshViews.registers 1 1 data u.other u.retry u.earlier
  (BoomFreshViews.registers 0 0 0 0 0 x.1).2

theorem input (valid ready other : Bit) (bus retry old : Word) :
    (BoomFreshViews.registers ready valid bus other retry old).2 = old := rfl

theorem positioned (u : Access) (ok : aligned u.q) :
    (operand u &&& byteMask u.q.addr u.q.size) =
      RVFI.extend u.payload u.q.size true <<< lane (u.q.addr.zeroExtend 64) := by
  dsimp only [operand,BoomFreshViews.request,BoomFreshViews.registers,BoomFreshViews.replicate,
    byteMask,RVFI.extend,lane,aligned] at *
  bv_decide -structures -enums -fixedInt -embeddedConstraintSubst -andFlattening

theorem store (u : Access) (d : Beat) (ok : aligned u.q) (cmd : u.q.cmd = 1) :
    storeHW u.q.addr u.q.size u.q.cmd d (operand u) =
    merge (d.extractLsb' 0 64) u.payload (u.q.addr.zeroExtend 64) u.q.size := by
  have hi : storeHW u.q.addr u.q.size u.q.cmd d (operand u) =
      storeHW u.q.addr u.q.size u.q.cmd (0#64 ++ d.extractLsb' 0 64) (operand u) := by
    unfold storeHW
    bv_decide -structures -enums -fixedInt -embeddedConstraintSubst -andFlattening
  have maskEq : byteMask u.q.addr u.q.size =
      RVFI.extend (-1) u.q.size true <<< lane (u.q.addr.zeroExtend 64) := by
    unfold byteMask RVFI.extend lane
    bv_decide -structures -enums -fixedInt
  rw [hi,aligned_store _ _ _ _ _ (.inl cmd) ok,positioned _ ok,maskEq]
  rfl

-- Residency under the real metadata arbiter. The active installation
-- can race a probe. Later writes may touch other sets or other ways,
-- and a same-way permission upgrade can retain the watched tag.
def setOf (l : Line) := l.addr.extractLsb' 6 6
def tagOf (l : Line) := l.addr.extractLsb' 12 20

def nextTags (l : Line) (t : Tags) (m p : Permission.Write) :=
  (Permission.step m p t (setOf l) 0 0 0 64).2.2.2.2.2.2

def install (l : Line) (coh : BitVec 2) : Permission.Write :=
  let (v,i,w,q,t) := Permission.installHW 13 coh l.addr (1#8 <<< l.way)
  ⟨v,i,w,q,t⟩

def replaceOK (l : Line) (w : Permission.Write) :=
  w.valid = 1 → w.idx = setOf l → ∀ k, Permission.selected w.way k = true →
    (w.coh ≠ 0 ∧ w.tag = tagOf l ↔ k = l.way)

inductive History (l : Line) : Tags → Prop
  | beginAt {old} (swept : Permission.Sweep (setOf l) 64 old)
      (p : Permission.Write) (coh : BitVec 2) (live : coh ≠ 0) :
      History l (nextTags l old (install l coh) p)
  | next {old} (prev : History l old) (m p : Permission.Write)
      (write : replaceOK l m) (probe : m.valid ≠ 1 → replaceOK l p) :
      History l (nextTags l old m p)

private theorem comparator (l : Line) (high : l.addr.extractLsb' 32 8 = 0)
    (t : Tags) (k : Way) (c : BitVec 2) (tag : BitVec 20)
    (data : Permission.cell t k = c ++ tag) :
    matchesTag t l.addr k = true ↔ c ≠ 0 ∧ tag = tagOf l := by
  unfold matchesTag tagOf
  rw [data]
  bv_decide -structures -enums

theorem unique (l : Line) (high : l.addr.extractLsb' 32 8 = 0)
    (t : Tags) (h : History l t) : resident l t := by
  intro k
  induction h with
  | @beginAt old swept p coh good =>
    let m := install l coh
    have init : m = ⟨1,setOf l,1#8 <<< l.way,coh,tagOf l⟩ := by
      unfold m install
      rw [Permission.install]
      rfl
    have cell := (Permission.metadata_step m p old (setOf l) 0 0 0 64 k).2.2.2.2.2.2
    change Permission.cell (nextTags l old m p) k = _ at cell
    have chosen : Permission.selected (1#8 <<< l.way) k = true ↔ k = l.way := by
      dsimp only [Permission.selected,Way]
      bv_decide -structures -fixedInt -enums
    rw [init] at cell
    rw [if_neg (by decide)] at cell
    simp only [if_true,true_and,chosen,Permission.cleared swept] at cell
    change matchesTag (nextTags l old m p) _ _ = true ↔ _
    rw [init]
    by_cases eq : k = l.way
    · rw [if_pos eq] at cell
      rw [comparator l high _ _ _ _ cell]
      exact ⟨fun _ => eq,fun _ => ⟨good,rfl⟩⟩
    · rw [if_neg eq] at cell
      unfold matchesTag; rw [cell]; simp [eq]
  | @next old prev m p write probe ih =>
    have cell := (Permission.metadata_step m p old (setOf l) 0 0 0 64 k).2.2.2.2.2.2
    change Permission.cell (nextTags l old m p) k = _ at cell
    rw [if_neg (by decide)] at cell
    split at cell
    · rename_i fire
      split at cell
      · rename_i on
        exact (comparator l high _ _ _ _ cell).trans (write fire on.1.symm k on.2)
      · unfold matchesTag at ih ⊢
        rw [cell]
        exact ih
    · rename_i free
      split at cell
      · rename_i on
        exact (comparator l high _ _ _ _ cell).trans (probe free on.1 on.2.1.symm k on.2.2)
      · unfold matchesTag at ih ⊢
        rw [cell]
        exact ih

end SailBridge.BoomFresh
