import AtomCounter
import AtomRAM

/-! An online sufficient condition for global order. The scheduler knows
only current RAM, the next permissible rank at each hart and physical
counter state. No reservation oracle or future trace is an input. -/
namespace SailBridge.AtomSchedule
open AtomOrder RVWMO Memory Memory.Scalar
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

abbrev Tiles := Nat → Bool
abbrev File := Nat → AtomCounter.State
abbrev Pins := Nat → AtomCounter.Bus
abbrev Slots := Nat → AtomCounter.Line → Word × Size

def line (e : Event) : AtomCounter.Line := e.addr.extractLsb' 6 34
def target (slot : Slots) (e : Event) := slot e.hart (line e) = (e.addr,e.size)

def tick (b : Tiles) (q : File) (p : Pins) : File :=
  fun h => (AtomCounter.step (b h) (q h) (p h)).1

-- Local contracts on this edge. A live reservation retains read
-- permission. A write needs exclusion for every published byte. The
-- owner relation must come from the cache and fabric, independently
-- of the decision on SC. Events are serialized at this interface.
structure Link (b : Tiles) (slot : Slots) (q : File) (p : Pins)
    (o : Option Event) (owner : Nat → Nat → Prop) : Prop where
  legal : ∀ h, AtomCounter.legal (b h) (p h) = true
  acquire : ∀ h, AtomCounter.accepted (b h) (p h) = 1 → AtomCounter.lr (b h) (p h) = 1 →
    ∃ r, o = some r ∧ r.hart = h ∧ r.kind = .lr ∧ line r = AtomCounter.block (p h) ∧ target slot r
  consume : ∀ f, o = some f → (f.kind = .lr ∨ f.kind = .sc ∨ writes f = true) →
    (p f.hart).d = 1
  shared : ∀ e, target slot e → AtomCounter.valid (q e.hart) → (q e.hart).line = line e →
    ∀ i, i < width e.size → owner e.hart (e.addr.toNat + i)
  exclusive : ∀ f, o = some f → ∀ x, covers (effect f) x = true → ∀ h, owner h x → f.hart = h
  result : ∀ e, o = some e → e.kind = .sc →
    target slot e ∧ line e = AtomCounter.block (p e.hart) ∧ AtomCounter.sc (b e.hart) (p e.hart) = 1 ∧
    e.result.toNat = (AtomCounter.step (b e.hart) (q e.hart) (p e.hart)).2.toNat

-- Only this direction is needed. Counters may expire early.
def Guard (slot : Slots) (q : File) (pre : List Event) :=
  ∀ e, target slot e → AtomCounter.valid (q e.hart) → (q e.hart).line = line e →
    held e pre.reverse = true

variable {b : Tiles} {slot : Slots} {q : File} {p : Pins} {o : Option Event}
    {owner : Nat → Nat → Prop} {pre : List Event}

theorem preserve (old : Guard slot q pre) (port : Link b slot q p o owner) :
    Guard slot (tick b q p) (pre ++ o.toList) := by
  intro e hit live atLine
  by_cases was : AtomCounter.valid (q e.hart)
  · have same := (AtomCounter.countdown _ _ _ was (port.legal e.hart) live).2.symm.trans atLine
    have prev := old e hit was same
    cases o with
    | none => simpa using prev
    | some f =>
      have idle (a : f.hart = e.hart) (k : f.kind = .lr ∨ f.kind = .sc ∨ writes f = true) :
          False := by
        have d := port.consume f rfl k
        rw [a] at d
        exact AtomCounter.consume _ _ _ was d live
      have quiet : breaks e f = false := by
        simp only [breaks,Bool.or_eq_false_iff,Bool.and_eq_false_imp,beq_iff_eq,
          List.any_eq_false,List.mem_range]
        constructor
        · intro h
          exact ⟨Bool.eq_false_iff.mpr (fun l => idle h.symm (.inl (beq_iff_eq.mp l))),
            Bool.eq_false_iff.mpr (fun s => idle h.symm (.inr (.inl (beq_iff_eq.mp s))))⟩
        · intro i hi write
          have issuer := port.exclusive f rfl _ write _ (port.shared e hit was same i hi)
          exact idle issuer (.inr (.inr (Bool.and_eq_true_iff.mp write).1))
      simp [held,quiet,prev]
  · obtain ⟨a,l,block,_⟩ := AtomCounter.acquired _ _ _ (port.legal e.hart) was live
    obtain ⟨r,rfl,h,k,addr,mapped⟩ := port.acquire _ a l
    have eq : line r = line e := addr.trans (block.symm.trans atLine)
    unfold target at mapped
    rw [h,eq,hit] at mapped
    have pairedHere : paired e r = true := by
      simp only [paired,Bool.and_eq_true,beq_iff_eq]
      exact ⟨⟨⟨h.symm,k⟩,congrArg Prod.fst mapped⟩,congrArg Prod.snd mapped⟩
    simp [held,pairedHere]

theorem authorized {e : Event} (old : Guard slot q pre) (port : Link b slot q p (some e) owner)
    (win : success e = true) : held e pre.reverse = true := by
  simp only [success,Bool.and_eq_true,beq_iff_eq] at win
  obtain ⟨hit,addr,k,v⟩ := port.result e rfl win.1
  have live : AtomCounter.valid (q e.hart) ∧ (q e.hart).line = AtomCounter.block (p e.hart) := by
    apply Classical.byContradiction
    intro miss
    rw [win.2,(AtomCounter.decision _ _ _).mpr ⟨k,miss⟩] at v
    contradiction
  exact old e hit live.1 (live.2.trans addr.symm)

abbrev Ranks := Nat → Nat
def mark (r : Ranks) (e : Event) : Ranks := fun h => if h = e.hart then e.rank + 1 else r h

-- Any interleaving, with arbitrarily many non-issuing clocks. Read
-- responses use the current byte map. The store and AMO payloads are
-- computed from the event, and a failed SC has no write enable.
inductive Path (b : Tiles) (slot : Slots) (init : RAM) :
    File → RAM → Ranks → List Event → Prop where
  | reset (q : File) (off : ∀ h, ¬ AtomCounter.valid (q h)) : Path b slot init q init (fun _ => 0) []
  | stall {q m r pre p owner} (path : Path b slot init q m r pre)
      (port : Link b slot q p none owner) : Path b slot init (tick b q p) m r pre
  | issue {q m r pre p owner e} (path : Path b slot init q m r pre)
      (port : Link b slot q p (some e) owner) (fresh : r e.hart ≤ e.rank)
      (shape : well e = true) (aligned : Sequence.aligned e.addr e.size = true)
      (response : reads e = true → test m (sample e) = true) :
      Path b slot init (tick b q p) (update m (effect e)) (mark r e) (pre ++ [e])

def Ahead (r : Ranks) (xs : List Event) := ∀ f ∈ xs, r f.hart ≤ f.rank

theorem later {r e post} (bound : Ahead (mark r e) post) :
    post.all (legal Event.rank e) = true ∧ visible pre e post = pre.map effect := by
  have lt (f) (mem : f ∈ post) (same : f.hart = e.hart) : e.rank < f.rank := by
    simpa [mark,same] using bound f mem
  have empty : Buffer.localWrites (sample e) (post.map effect) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    simp only [AtomOrder.effect,sample,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact fun h => Nat.lt_asymm (lt f hf h.1) h.2
  refine ⟨List.all_eq_true.mpr ?_,by simp [visible,empty]⟩
  intro f hf
  by_cases same : f.hart = e.hart
  · simp [legal,lt f hf same]
  · simp [legal,Ne.symm same]

-- The continuation can be any higher-ranked suffix. The induction
-- carries no assumption about a completed order, or about any LR.
theorem reachable {init m r} (path : Path b slot init q m r pre) :
    Guard slot q pre ∧ m = (pre.map effect).foldl update init ∧
    ∀ post, Ahead r post → walk Event.rank init pre post = true →
      check Event.rank init (pre ++ post) = true := by
  induction path with
  | reset q off => exact ⟨fun e _ live => (off _ live).elim,rfl,fun _ _ h => h⟩
  | stall _ port ih => exact ⟨by simpa using preserve ih.1 port,ih.2⟩
  | @issue q m r pre p owner e _ port fresh shape aligned response ih =>
    refine ⟨preserve ih.1 port,by simp [ih.2.1],?_⟩
    intro post bound tail
    rw [List.append_assoc,List.singleton_append]
    apply ih.2.2 (e :: post)
    · intro f mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact fresh
      · have next := bound f mem
        unfold mark at next
        split at next
        next same => rw [same]; omega
        next => exact next
    obtain ⟨legalPost,vis⟩ := later (pre := pre) bound
    have read : (!reads e || test ((visible pre e post).foldl update init) (sample e)) = true := by
      rw [vis,← ih.2.1]
      cases h : reads e
      · rfl
      · exact response h
    have sc : (!success e || held e pre.reverse) = true := by
      cases h : success e
      · rfl
      · exact authorized ih.1 port h
    simp only [walk,valid,legalPost,shape,aligned,read,sc,tail,Bool.and_self]

theorem order {init m r} (path : Path b slot init q m r pre) :
    check Event.rank init pre = true := by
  simpa using (reachable path).2.2 [] (by simp [Ahead]) rfl

theorem pair {init m r e post es} (path : Path b slot init q m r es)
    (cut : es = pre ++ e :: post) (win : success e = true) :
    ∃ a lr mid, Pair init pre e a lr mid := atomicity (order path) cut win

end SailBridge.AtomSchedule
