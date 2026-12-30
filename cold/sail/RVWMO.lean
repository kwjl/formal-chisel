import ByteRAM

/-! A sufficient global-order witness for finite executions of ordinary
naturally aligned scalar loads and stores. We certify the stronger ordering
of *all* same-hart memory instructions. This includes every PPO edge and
allows arbitrary interleaving of distinct harts. No LR/SC, AMOs or MMIO. -/
namespace SailBridge.RVWMO
open Memory Memory.Scalar
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Op where
  hart : Nat
  rank : Nat
  clock : Nat
  addr : Word
  size : Size
  store : Bool
  data : Word
  deriving DecidableEq, Repr

def PO (a b : Op) := a.hart = b.hart ∧ a.rank < b.rank

def covers (e : Op) (x : Nat) : Bool :=
  e.store && decide (e.addr.toNat ≤ x ∧ x < e.addr.toNat + width e.size)

def octet (e : Op) (x : Nat) :=
  (payload e.data e.size).extractLsb' (8*(x-e.addr.toNat)) 8

-- Most recent byte after a chronological prefix. The initial byte
-- function is independent of the loads and concrete store observations.
abbrev RAM := Nat → Byte

def update (m : RAM) (e : Op) : RAM :=
  fun x => if covers e x then octet e x else m x

def test (m : RAM) (e : Op) : Bool :=
  Sequence.aligned e.addr e.size &&
  (e.store || (List.range (width e.size)).all fun i => byte e.data i == m (e.addr.toNat + i))

def accept (m : RAM) : List Op → Bool
  | [] => true
  | e :: es => test m e && es.all (fun f => e.hart != f.hart || e.rank < f.rank) &&
      accept (update m e) es

theorem ordered {m es} (ok : accept m es = true) :
    es.Pairwise (fun a b => a.hart = b.hart → a.rank < b.rank) := by
  induction es generalizing m with
  | nil => exact .nil
  | cons e es ih =>
    simp only [accept,Bool.and_eq_true,List.all_eq_true] at ok
    refine .cons (fun f hf same => ?_) (ih ok.2)
    simpa [same] using ok.1.2 f hf

theorem atCut {m es} (ok : accept m es = true) {pre post : List Op} {e}
    (cut : es = pre ++ e :: post) :
    test (pre.foldl update m) e = true ∧ ∀ f ∈ post, ¬PO f e := by
  subst es
  have order := (List.pairwise_cons.mp (List.pairwise_append.mp (ordered ok)).2.1).1
  refine ⟨?_,fun f hf h => Nat.lt_asymm (order f hf h.1.symm) h.2⟩
  clear order
  induction pre generalizing m with
  | nil => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  | cons a pre ih => exact ih (Bool.and_eq_true_iff.mp ok).2

-- Chronological split at the last eligible writer. Stores after the
-- load in global order are candidates too when earlier in program order.
def Candidate (init : RAM) (pre : List Op) (e : Op) (post : List Op) (x : Nat) (v : Byte) :=
  let writes := pre ++ post.filter (fun f => f.hart == e.hart && f.rank < e.rank)
  ((∀ f ∈ writes, covers f x = false) ∧ v = init x) ∨
  ∃ earlier w later, writes = earlier ++ w :: later ∧ covers w x = true ∧
      (∀ f ∈ later, covers f x = false) ∧ v = octet w x

theorem latest (m : RAM) (xs : List Op) (x : Nat) :
    ((∀ f ∈ xs, covers f x = false) ∧ xs.foldl update m x = m x) ∨
    ∃ earlier w later, xs = earlier ++ w :: later ∧ covers w x = true ∧
      (∀ f ∈ later, covers f x = false) ∧ xs.foldl update m x = octet w x := by
  induction xs generalizing m with
  | nil => exact .inl ⟨by simp,rfl⟩
  | cons a xs ih =>
    rcases ih (update m a) with ⟨quiet,eq⟩|⟨pre,w,post,cut,hit,quiet,eq⟩
    · by_cases h : covers a x = true
      · exact .inr ⟨[],a,xs,rfl,h,quiet,eq.trans (if_pos h)⟩
      · exact .inl ⟨by simpa [h] using quiet,eq.trans (if_neg h)⟩
    · exact .inr ⟨a::pre,w,post,congrArg (a :: ·) cut,hit,quiet,eq⟩

theorem bytes {m : RAM} {e : Op} (ok : test m e = true) (read : e.store = false) :
    ∀ i, i < width e.size → byte e.data i = m (e.addr.toNat + i) := by
  simpa [test,read,List.all_eq_true] using (Bool.and_eq_true_iff.mp ok).2

theorem loadValue {m es} (ok : accept m es = true) {pre post : List Op} {e}
    (cut : es = pre ++ e :: post) (load : e.store = false) (i : Nat) (hi : i < width e.size) :
    Candidate m pre e post (e.addr.toNat + i) (byte e.data i) := by
  obtain ⟨yes,none⟩ := atCut ok cut
  have empty : post.filter (fun f => f.hart == e.hart && f.rank < e.rank) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    simpa [PO] using none f hf
  unfold Candidate
  rw [empty,List.append_nil,bytes yes load i hi]
  exact latest _ _ _

end SailBridge.RVWMO
