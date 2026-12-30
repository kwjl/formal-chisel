import ParallelMemory

/-! Derive a prefix-consistent memory order by sorting on physical
clock and then hart. The list need not be supplied by a scheduler. -/
noncomputable section
namespace SailBridge.Parallel
open AtomOrder AtomSchedule
open NativeSystem.FabricRTL (Network)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {z : Network} {c : Chip} {m : RVWMO.RAM} {n : Nat} {e : Event}
  {xs ys pre post : List Event}

theorem ahead (cut : c.row n = xs ++ e :: ys) (future : ∀ g ∈ post, n+1 ≤ g.rank) :
    Ahead (mark (fun _ => 0) e) (ys ++ post) := by
  intro f mem
  unfold mark
  split
  next same =>
    rcases List.mem_append.mp mem with a|a
    · exact ((separate cut).2 f a same.symm).elim
    have eq := c.stamp (n := n) (e := e) (by rw [cut]; simp)
    rw [eq.1]
    exact future f a
  exact Nat.zero_le _

variable (p : Ports z c) (s : Storage c m) (pairs : Exact c)
include p s pairs

theorem batch (cut : c.row n = xs ++ ys) (future : ∀ g ∈ post, n+1 ≤ g.rank)
    (tail : walk Event.rank m (c.issued (n+1)) post = true) :
    walk Event.rank m (c.issued n ++ xs) (ys ++ post) = true := by
  induction ys generalizing xs with
  | nil => simpa [Chip.issued,cut] using tail
  | cons e ys ih =>
    obtain ⟨ordered,vis⟩ := later (pre := c.issued n ++ xs) (ahead cut future)
    obtain ⟨shape,al⟩ := shape p (e := e) (n := n) (by rw [cut]; simp)
    have read : (!reads e ||
        RVWMO.test ((visible (c.issued n ++ xs) e (ys ++ post)).foldl RVWMO.update m) (sample e)) = true := by
      rw [vis]
      cases rd : reads e
      · rfl
      · exact response p s cut rd
    have sc : (!success e || held e (c.issued n ++ xs).reverse) = true := by
      cases win : success e
      · rfl
      · exact scGuard p pairs cut win
    rw [List.cons_append,walk,Bool.and_eq_true]
    constructor
    · simp only [valid,ordered,shape,al,read,sc,Bool.and_self]
    rw [List.append_assoc]
    exact ih (by simp [cut])

theorem extend (n : Nat) (future : ∀ g ∈ post, n ≤ g.rank)
    (tail : walk Event.rank m (c.issued n) post = true) :
    check Event.rank m (c.issued n ++ post) = true := by
  induction n generalizing post with
  | zero => exact tail
  | succ n ih =>
    rw [Chip.issued,List.append_assoc]
    apply ih
    · intro f mem
      rcases List.mem_append.mp mem with a|a
      · exact Nat.le_of_eq (c.stamp a).1.symm
      exact Nat.le_of_succ_le (future f a)
    simpa using batch p s pairs (xs := []) (ys := c.row n) (by simp) future tail

theorem order (n : Nat) : check Event.rank m (c.issued n) = true := by
  simpa using extend p s pairs (post := []) n (by simp) rfl

theorem program (cut : c.issued n = pre ++ e :: post) {f} (later : f ∈ post)
    (same : e.hart = f.hart) : e.rank < f.rank := by
  rcases AtomOrder.order (order p s pairs n) cut later same with lt | ⟨lt,_,_,eq⟩
  · exact lt
  omega

theorem bytes (cut : c.issued n = pre ++ e :: post) (read : reads e = true)
    {k} (lt : k < width e.size) :
    RVWMO.Candidate m (pre.map effect) (sample e) (post.map effect)
      (e.addr.toNat + k) (Memory.byte e.result k) :=
  loadValue (order p s pairs n) cut read k lt

theorem pairing (cut : c.issued n = pre ++ e :: post) (win : success e = true) :
    ∃ a lr mid, Pair m pre e a lr mid := atomicity (order p s pairs n) cut win

omit p s pairs in
theorem stable (c : Chip) (n k : Nat) : ∃ tail, c.issued (n+k) = c.issued n ++ tail := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨xs,eq⟩ := ih
    exact ⟨xs ++ c.row (n+k),by rw [Nat.add_succ,Chip.issued,eq,List.append_assoc]⟩

-- Every accepted hardware transaction has finitely many predecessors,
-- independent of future stalls or the number of later events.
omit p s pairs in
theorem predecessors {h} (a : c.Active n h) :
    ∃ before : List Event, before.length < (n+1) * c.harts ∧
      ∀ k, ∃ after, c.issued (n+1+k) = before ++ c.event n h :: after := by
  have mem : c.event n h ∈ c.issued (n+1) :=
    by rw [Chip.issued]; exact List.mem_append_right _ (c.members.mpr ⟨h,a,rfl⟩)
  obtain ⟨l,r,cut⟩ := List.append_of_mem mem
  have len := c.bounded (n+1)
  rw [cut,List.length_append,List.length_cons] at len
  refine ⟨l,by omega,fun k => ?_⟩
  obtain ⟨tail,eq⟩ := stable c (n+1) k
  exact ⟨r ++ tail,by simp [eq,cut]⟩

end SailBridge.Parallel
