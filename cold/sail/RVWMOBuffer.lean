import RVWMORam

/-! A more permissive sufficient order for ordinary scalar accesses.
The input era numbers separate regions at ordering fences. A plain
store has no destination register to source a dependency, so the one
relaxation admitted here is store to load within the same region. -/
namespace SailBridge.RVWMO.Buffer
open Memory Memory.Scalar
set_option maxRecDepth 20000

abbrev Epoch := Op → Nat

-- If b precedes a in program order but follows it in memory order,
-- a must be a load and b an earlier buffered store, with no fence.
def legal (era : Epoch) (a b : Op) :=
  a.hart != b.hart || a.rank < b.rank ||
  (b.rank < a.rank && b.store && !a.store && era a == era b)

def localWrites (e : Op) (post : List Op) :=
  post.filter (fun f => f.hart == e.hart && f.rank < e.rank)

def check (era : Epoch) (m : RAM) : List Op → Bool
  | [] => true
  | e :: es => es.all (legal era e) &&
      test ((localWrites e es).foldl update m) e && check era (update m e) es

theorem cut {era m es} (ok : check era m es = true) {pre post : List Op} {e}
    (splitAt : es = pre ++ e :: post) :
    (∀ f ∈ post, legal era e f = true) ∧
    test ((pre ++ localWrites e post).foldl update m) e = true := by
  subst es
  induction pre generalizing m with
  | nil =>
    simp only [List.nil_append,check,Bool.and_eq_true,List.all_eq_true] at ok
    exact ok.1
  | cons a pre ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem reordered {era m es} (ok : check era m es = true) {pre post : List Op} {e f}
    (splitAt : es = pre ++ e :: post) (later : f ∈ post) (prior : PO f e) :
    f.store ∧ e.store = false ∧ era e = era f := by
  have h := (cut ok splitAt).1 f later
  simp [legal,prior.1,prior.2,Nat.not_lt.mpr (Nat.le_of_lt prior.2)] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem distinct {era m es} (ok : check era m es = true) {pre post : List Op} {e f}
    (splitAt : es = pre ++ e :: post) (later : f ∈ post) (hart : e.hart = f.hart) :
    e.rank ≠ f.rank := by
  have h := (cut ok splitAt).1 f later
  intro eq
  simp [legal,hart,eq] at h

theorem loadValue {era m es} (ok : check era m es = true) {pre post : List Op} {e}
    (splitAt : es = pre ++ e :: post) (read : e.store = false) (i : Nat) (hi : i < width e.size) :
    Candidate m pre e post (e.addr.toNat + i) (byte e.data i) := by
  rw [bytes (cut ok splitAt).2 read i hi]
  exact latest _ _ _

-- Execute each read at its global cut with the same-hart pending
-- writes applied in global order. Never publish that forwarding view.
theorem project (m : RAM) (s : State) (history : List Op) (e : Op)
    (h : agrees s m (history ++ [e])) :
    agrees (history.foldl advance s) (history.foldl update m) [e] := by
  induction history generalizing s m with
  | nil => exact h
  | cons a xs ih => exact ih _ _ (step h)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 in
theorem read {era m es} (ok : check era m es = true) {pre post : List Op} {e}
    (splitAt : es = pre ++ e :: post) (load : e.store = false) (s : State) :
    let writers := pre ++ localWrites e post
    let initialState := seed s m (footprint (writers ++ [e]))
    let view := writers.foldl advance initialState
    read_ram .Read_plain (.Physaddr e.addr) (width e.size) false view =
      .ok (payload e.data e.size,()) view := by
  let writers := pre ++ localWrites e post
  have h := project _ _ writers e (initial s m (writers ++ [e]))
  apply ram
  intro i hi
  rw [bytes (cut ok splitAt).2 load i hi]
  exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

-- A strict witness remains valid even with every operation separated
-- by a fence. Later stores from this hart cannot be eligible.
theorem stronger {m es} (ok : accept m es = true) (era : Epoch) : check era m es = true := by
  induction es generalizing m with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨yes,none⟩ := atCut ok (pre := []) (post := xs) (e := a) rfl
    have empty : localWrites a xs = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro f hf
      simpa [PO] using none f hf
    simp only [accept,Bool.and_eq_true,List.all_eq_true] at ok
    simp only [check,empty,List.foldl_nil,ok.1.1,ih ok.2,Bool.and_true,List.all_eq_true]
    intro f hf
    exact Bool.or_eq_true_iff.mpr (.inl (ok.1.2 f hf))

namespace Example

def op (h n addr val : Nat) (w : Bool) (sz : Size := 2) : Op :=
  ⟨h,n,0,BitVec.ofNat 64 addr,sz,w,BitVec.ofNat 64 val⟩

-- Each hart stores one and then reads zero at the other address.
def sb := [op 0 1 4 0 false, op 1 1 0 0 false, op 0 0 0 1 true, op 1 0 4 1 true]

theorem storeBuffering :
    check (fun _ => 0) (fun _ => 0) sb = true ∧
    check Op.rank (fun _ => 0) sb = false ∧ accept (fun _ => 0) sb = false := by decide

-- A younger local byte store supplies byte 1. The remote store provides
-- the other three bytes. A stale read or wrong-hart forward is rejected.
def overlay (v h : Nat) := [op 1 0 0 0x12345678 true,op 0 1 0 v false,op h 0 1 0xaa true 0]

theorem forwarded :
    check (fun _ => 0) (fun _ => 0) (overlay 0x1234aa78 0) = true ∧
    check (fun _ => 0) (fun _ => 0) (overlay 0x12345678 0) = false ∧
    check (fun _ => 0) (fun _ => 0) (overlay 0x1234aa78 2) = false := by decide

end Example
end SailBridge.RVWMO.Buffer
