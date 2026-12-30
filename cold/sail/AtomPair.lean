import AtomOrder

/-! Recover the actual paired LR at any successful SC. The latest
writer for each LR byte still supplies that byte just before SC. -/
namespace SailBridge.AtomOrder
open RVWMO Memory
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem reservation {e xs} (h : held e xs = true) :
    ∃ left r mid, xs.reverse = left ++ r :: mid ∧ paired e r = true ∧
      ∀ f ∈ mid, breaks e f = false := by
  induction xs with
  | nil => contradiction
  | cons f xs ih =>
    simp only [held,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at h
    rcases h with a|⟨keep,b⟩
    · exact ⟨xs.reverse,f,[],List.reverse_cons,a,by simp⟩
    obtain ⟨left,r,mid,eq,pair,clear⟩ := ih b
    refine ⟨left,r,mid ++ [f],by simp [eq],pair,?_⟩
    intro g hg
    rcases List.mem_append.mp hg with here|last
    · exact clear _ here
    · exact (List.mem_singleton.mp last).symm ▸ keep

theorem clean {e f} (h : breaks e f = false) :
    (f.hart = e.hart → f.kind ≠ .lr ∧ f.kind ≠ .sc) ∧
    ∀ i, i < width e.size → covers (effect f) (e.addr.toNat + i) = false := by
  simp only [breaks,Bool.or_eq_false_iff,Bool.and_eq_false_imp,beq_iff_eq,
    List.any_eq_false,List.mem_range] at h
  constructor
  · intro same
    simpa using h.1 same.symm
  · simpa using h.2

-- Explicit chronological split at the source, extending up to the SC.
-- Even a write of the same value is excluded. The condition on all
-- writers in this sufficient model is stronger than remote exclusion.
def Origin (m : RAM) (pre : List Event) (lr : Event) (mid : List Event)
    (x : Nat) (v : Byte) : Prop :=
  ((∀ w ∈ pre ++ lr :: mid, covers (effect w) x = false) ∧ v = m x) ∨
  ∃ start w tail, pre = start ++ w :: tail ∧ covers (effect w) x = true ∧
    (∀ f ∈ tail ++ lr :: mid, covers (effect f) x = false) ∧ v = octet (effect w) x

theorem origin {m : RAM} {pre : List Event} {lr : Event} {mid : List Event} {x : Nat}
    (no : ∀ f ∈ lr :: mid, covers (effect f) x = false) :
    Origin m pre lr mid x ((pre.map effect).foldl update m x) := by
  rcases latest m (pre.map effect) x with ⟨quiet,eq⟩ | ⟨start,w,tail,splitAt,writesHere,last,eq⟩
  · refine .inl ⟨?_,eq⟩
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact quiet _ (List.mem_map_of_mem h)
    · exact no _ h
  · obtain ⟨a,b,cut,rfl,rest⟩ := List.map_eq_append_iff.mp splitAt
    obtain ⟨c,d,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rest
    refine .inr ⟨a,c,d,cut,writesHere,?_,eq⟩
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact last _ (List.mem_map_of_mem h)
    · exact no _ h

structure Pair (m : RAM) (pre : List Event) (e : Event) (a : List Event)
    (r : Event) (mid : List Event) : Prop where
  history : pre = a ++ r :: mid
  hart : e.hart = r.hart
  earlier : r.rank < e.rank
  lr : r.kind = .lr
  address : e.addr = r.addr
  size : e.size = r.size
  latest : ∀ f ∈ mid, f.hart = e.hart → f.kind ≠ .lr ∧ f.kind ≠ .sc
  clear : ∀ f ∈ mid, ∀ i, i < width e.size → covers (effect f) (e.addr.toNat + i) = false
  atomicity : ∀ i, i < width e.size →
    Origin m a r mid (e.addr.toNat + i) (byte r.result i)

theorem atomicity {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (sc : success e = true) :
    ∃ a r mid, Pair m pre e a r mid := by
  have h := cut ok splitAt
  simp only [valid,Bool.and_eq_true,sc,Bool.not_true,Bool.false_or] at h
  obtain ⟨a,r,mid,hist,p,clear⟩ := reservation h.2
  rw [List.reverse_reverse] at hist
  simp only [paired,Bool.and_eq_true,beq_iff_eq] at p
  obtain ⟨⟨⟨hart,kind⟩,addr⟩,size⟩ := p
  have before : es = a ++ r :: (mid ++ e :: post) := by simp [splitAt,hist]
  have ranked := order (f := e) ok before (by simp) hart.symm
  have lt : r.rank < e.rank := ranked.resolve_right (fun q => by simp [kind] at q)
  refine ⟨a,r,mid,hist,hart,lt,kind,addr,size,fun f hf => (clean (clear f hf)).1,
    fun f hf => (clean (clear f hf)).2,?_⟩
  intro i hi
  have read := observed ok before (by simp [reads,kind])
  rw [noForward ok before (by simp [kind])] at read
  have eq := bytes read rfl i (show i < width r.size by rwa [← size])
  change byte r.result i = (a.map effect).foldl update m (r.addr.toNat + i) at eq
  rw [← addr] at eq
  rw [eq]
  apply origin
  intro f hf
  rcases List.mem_cons.mp hf with eqf|mem
  · simp [eqf,covers,effect,writes,kind]
  · exact (clean (clear f mem)).2 i hi

end SailBridge.AtomOrder
