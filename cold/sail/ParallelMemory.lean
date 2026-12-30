import ParallelReserve

/-! Local byte transfer obligations for simultaneous S2 requests. No
choice of a winning port or global order occurs in the interface. -/
noncomputable section
namespace SailBridge.Parallel
open NativeSystem.FabricRTL (Network)
open AtomOrder RVWMO
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev image (m : RAM) (xs : List Event) := (xs.map effect).foldl update m

structure Storage (c : Chip) (m : RAM) where
  Loc : Type
  cell : Nat → Loc → Nat → Option Memory.Byte
  initial : ∀ l x v, cell 0 l x = some v → v = m x
  transfer : ∀ n l x v, cell (n+1) l x = some v →
    ((∃ old, cell n old x = some v) ∧ ∀ f ∈ c.row n, covers (effect f) x = false) ∨
    ∃ f ∈ c.row n, covers (effect f) x = true ∧ v = octet (effect f) x
  lane : ∀ n h, c.Active n h → reads (c.event n h) = true →
    ∀ k, k < width (c.event n h).size →
      ∃ l, cell n l ((c.event n h).addr.toNat + k) =
        some (Memory.byte (ReservationNet.word (c.i n h)) k)

variable {z : Network} {c : Chip} {m : RAM} {n x : Nat} {e f : Event}
  {xs ys : List Event}

theorem unchanged (m : RAM) (off : ∀ f ∈ xs, covers (effect f) x = false) :
    image m xs x = m x := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    have skip := ih (update m (effect a)) (fun g mem => off g (by simp [mem]))
    exact skip.trans (by simp [update,off a (by simp)])

theorem changed (m : RAM) (mem : e ∈ xs) (wr : covers (effect e) x = true)
    (one : ∀ f ∈ xs, covers (effect f) x = true → f = e) :
    image m xs x = octet (effect e) x := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  have stay (rest : List Event) (s : RAM) (old : s x = octet (effect e) x)
      (ok : ∀ f ∈ rest, covers (effect f) x = true → f = e) :
      image s rest x = octet (effect e) x := by
    induction rest generalizing s with
    | nil => exact old
    | cons a tail ih =>
      refine ih (update s (effect a)) ?_ (fun g h => ok g (by simp [h]))
      unfold update
      split
      next yes => rw [ok a (by simp) yes]
      exact old
  rw [image,List.map_append,List.foldl_append,List.map_cons,List.foldl_cons]
  exact stay right _ (by simp [update,wr]) (fun g h => one g (by simp [h]))

variable (p : Ports z c)
include p

theorem single (a : e ∈ c.row n) (b : f ∈ c.row n) (u : covers (effect e) x = true)
    (v : covers (effect f) x = true) : e = f := by
  have eq := unique (writer p a u) (writer p b v)
  obtain ⟨i,_,rfl⟩ := c.members.mp a
  obtain ⟨j,_,rfl⟩ := c.members.mp b
  change i = j at eq
  rw [eq]

-- Any permutation of simultaneous events produces the same RAM,
-- including for two partial writes into the same machine word.
theorem commute (state : RAM) (a : xs.Perm (c.row n)) :
    image state xs = image state (c.row n) := by
  funext x
  by_cases some : ∃ e ∈ c.row n, covers (effect e) x = true
  · obtain ⟨f,mem,wr⟩ := some
    have all : ∀ g ∈ c.row n, covers (effect g) x = true → g = f := fun _ mg w => single p mg mem w wr
    exact (changed state (a.mem_iff.mpr mem) wr
      (fun g mg => all g (a.mem_iff.mp mg))).trans (changed state mem wr all).symm
  have off : ∀ f ∈ c.row n, covers (effect f) x = false :=
    fun f mem => Bool.eq_false_iff.mpr fun wr => some ⟨f,mem,wr⟩
  exact (unchanged state (fun f mem => off f (a.mem_iff.mp mem))).trans (unchanged state off).symm

variable (s : Storage c m)
theorem lineage (n : Nat) (l : s.Loc) (x v) (src : s.cell n l x = some v) :
    v = image m (c.issued n) x := by
  induction n generalizing l with
  | zero => exact s.initial _ _ _ src
  | succ n ih =>
    rw [Chip.issued,image,List.map_append,List.foldl_append]
    rcases s.transfer _ _ _ _ src with ⟨⟨old,fromOld⟩,off⟩ | ⟨f,mem,wr,rfl⟩
    · exact (ih old fromOld).trans (unchanged _ off).symm
    exact (changed _ mem wr (fun _ hm w => single p hm mem w wr)).symm

theorem shape (mem : e ∈ c.row n) :
    AtomOrder.well e = true ∧ Sequence.aligned e.addr e.size = true := by
  obtain ⟨h,active,rfl⟩ := c.members.mp mem
  exact ⟨ReservationNet.eventShape c.b (c.q n) (c.i n) ⟨h,n,n,c.arg n h⟩ (p.fields n h active)
    (Chip.data p.toPinsOK active),p.aligned _ _ active⟩

include s in
theorem response (cut : c.row n = xs ++ e :: ys) (rd : reads e = true) :
    test (image m (c.issued n ++ xs)) (sample e) = true := by
  have mem : e ∈ c.row n := by rw [cut]; simp
  simp only [test,sample,AtomOrder.effect,(shape p mem).2,Bool.true_and,Bool.false_or,
    List.all_eq_true,List.mem_range,beq_iff_eq]
  intro k lt
  have no : ∀ f ∈ xs, covers (effect f) (e.addr.toNat + k) = false :=
    fun f a => disjoint p mem (by rw [cut]; simp [a]) ((separate cut).1 f a) lt
  rw [image,List.map_append,List.foldl_append]
  refine Eq.trans ?_ (unchanged (image m (c.issued n)) no).symm
  obtain ⟨h,active,rfl⟩ := c.members.mp mem
  obtain ⟨l,src⟩ := s.lane n h active rd k lt
  rw [Chip.data p.toPinsOK active rd]
  exact lineage p s n l _ _ src

end SailBridge.Parallel
