import RVWMOBuffer
import SailAtom

/-! Finite global orders for ordinary scalar memory, RV64 Zaamo and Zalrsc.
An AMO has one position, with its old value read before its own update.
A failed SC is a non-writing marker that consumes the local reservation.
The optional relaxation is a plain store followed by a plain load within
one fence epoch. All other same-hart pairs retain program order. -/
namespace SailBridge.AtomOrder
open Memory Memory.Scalar RVWMO
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

inductive Kind
  | load | store | lr | sc | amo (f5 : BitVec 5)
  deriving DecidableEq, Repr

structure Event where
  hart : Nat
  rank : Nat
  clock : Nat
  addr : Word
  size : Size
  kind : Kind
  operand : Word
  result : Word
  deriving DecidableEq, Repr

def reads (e : Event) := match e.kind with
  | .load | .lr | .amo _ => true
  | _ => false

def writes (e : Event) := match e.kind with
  | .store | .amo _ => true
  | .sc => e.result == 0
  | _ => false

def value (e : Event) := match e.kind with
  | .amo f => SailAtom.amo f e.size e.result e.operand
  | _ => e.operand

-- This is the byte update only. It keeps the original rank and hart.
def effect (e : Event) : Op :=
  ⟨e.hart,e.rank,e.clock,e.addr,e.size,writes e,value e⟩

def sample (e : Event) : Op := {effect e with store := false, data := e.result}

def well (e : Event) : Bool :=
  let sz := e.size == 2 || e.size == 3
  let signed := RVFI.extend e.result e.size false == e.result
  match e.kind with
  | .load | .store => true
  | .lr => sz && signed
  | .sc => sz
  | .amo f => sz && signed && (SailAtom.operation f != .AMOCAS)

def success (e : Event) := e.kind == .sc && e.result == 0

-- Exact byte reservation. Conservatively exclude local overlapping
-- writes too. Every SC consumes the last LR, even an unsuccessful SC.
def breaks (e f : Event) :=
  (e.hart == f.hart && (f.kind == .lr || f.kind == .sc)) ||
    (List.range (width e.size)).any fun i => covers (effect f) (e.addr.toNat + i)

def paired (e r : Event) :=
  e.hart == r.hart && r.kind == .lr && e.addr == r.addr && e.size == r.size

def held (e : Event) : List Event → Bool
  | [] => false
  | f :: rest => paired e f || (!breaks e f && held e rest)

abbrev Epoch := Event → Nat

def legal (era : Epoch) (a b : Event) :=
  a.hart != b.hart || a.rank < b.rank ||
    (b.rank < a.rank && b.kind == .store && a.kind == .load && era a == era b)

def visible (pre : List Event) (e : Event) (post : List Event) :=
  pre.map effect ++ Buffer.localWrites (sample e) (post.map effect)

def valid (era : Epoch) (m : RAM) (pre : List Event) (e : Event) (post : List Event) :=
  post.all (legal era e) && well e && Sequence.aligned e.addr e.size &&
  (!reads e || test ((visible pre e post).foldl update m) (sample e)) &&
  (!success e || held e pre.reverse)

def walk (era : Epoch) (m : RAM) (pre : List Event) : List Event → Bool
  | [] => true
  | e :: post => valid era m pre e post && walk era m (pre ++ [e]) post

def check (era : Epoch) (m : RAM) (es : List Event) := walk era m [] es

theorem cut {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) : valid era m pre e post = true := by
  have aux (left right : List Event) (h : walk era m left (right ++ e :: post) = true) :
      valid era m (left ++ right) e post = true := by
    induction right generalizing left with
    | nil => simpa only [List.append_nil] using (Bool.and_eq_true_iff.mp h).1
    | cons a xs ih =>
      simpa only [List.append_assoc,List.singleton_append] using
        ih (left ++ [a]) (Bool.and_eq_true_iff.mp h).2
  subst es
  exact aux [] pre ok

theorem order {era m es} (ok : check era m es = true) {pre post : List Event} {e f}
    (splitAt : es = pre ++ e :: post) (later : f ∈ post) (same : e.hart = f.hart) :
    e.rank < f.rank ∨ (f.rank < e.rank ∧ f.kind = .store ∧ e.kind = .load ∧ era e = era f) := by
  have h := cut ok splitAt
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simpa [legal,same,and_assoc] using h.1.1.1.1 f later

theorem noForward {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (atomic : e.kind ≠ .load) :
    visible pre e post = pre.map effect := by
  have empty : Buffer.localWrites (sample e) (post.map effect) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    simp only [effect,sample,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    rintro ⟨same,lt⟩
    rcases order ok splitAt hf same.symm with h|h
    · exact Nat.lt_asymm lt h
    · exact atomic h.2.2.1
  unfold visible
  rw [empty,List.append_nil]

theorem observed {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (rd : reads e = true) :
    test ((visible pre e post).foldl update m) (sample e) = true := by
  have h := cut ok splitAt
  simp only [valid,Bool.and_eq_true,rd,Bool.not_true,Bool.false_or] at h
  exact h.1.2

theorem loadValue {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (rd : reads e = true)
    (i : Nat) (hi : i < width e.size) :
    Candidate m (pre.map effect) (sample e) (post.map effect)
      (e.addr.toNat + i) (byte e.result i) := by
  have eq := bytes (observed ok splitAt rd) rfl i hi
  change byte e.result i = (visible pre e post).foldl update m (e.addr.toNat + i) at eq
  rw [eq]
  exact latest _ _ _

theorem failure {e : Event} (sc : e.kind = .sc) (failed : e.result ≠ 0#64) (m : RAM) :
    update m (effect e) = m := by
  funext x
  simp [effect,writes,sc,failed,update,covers]

end SailBridge.AtomOrder
