import ProbeFairSystem
import ParallelStage

/-! A collector cannot remain midway through a dirty C response.
Use the translated writeback lock, FIFO alignment and physical
collector count, without any extra fairness on individual beats. -/
noncomputable section
namespace SailBridge.ProbeFair
open NativeSystem FabricRTL ProbeMatch Snoop
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

variable {z : Network} {h : Client} {p : Nat → Probe.PState} {pi : Nat → Probe.PInputs}
variable (x : Path z h p pi)

-- Wait for the next acceptance by this client. Competing clients can
-- transfer in between. The counter cannot change while we wait.
theorem waitingCount {t n : Nat} (lo : t ≤ n)
    (none : ∀ j, t ≤ j → j < n → ¬Collector.receive z h j) :
    Collector.left z h n = Collector.left z h t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ,Collector.left,Collector.arrives,pulse,if_neg (none _ (by omega) (by omega)),
      Snoop.next]
    exact ih (by omega) (fun j a b => none j a (by omega))

theorem nextBeat (u : Units x) (fair : FairC x) (t : Nat) (busy : Collector.left z h t ≠ 0) :
    ∃ n ≥ t, Collector.receive z h n ∧ (∀ j, t ≤ j → j < n → ¬Collector.receive z h j) ∧
      (Collector.left z h (n+1)).toNat + 1 = (Collector.left z h t).toNat := by
  have arrival : ∃ n ≥ t, 0 < (x.cs.get n).length := by
    apply Classical.byContradiction
    intro never
    obtain ⟨k,lo,idle⟩ := writeback x u t
    have clear : x.cs.held k = [] := by
      apply Classical.byContradiction
      intro full
      obtain ⟨n,ge,go⟩ := receive x.cs fair k full
      exact never ⟨n,by omega,go⟩
    have same := waitingCount (z := z) (h := h) lo (by
      intro j ge _ take
      apply never
      exact ⟨j,ge,by rw [x.cIn,Collector.arrives,pulse,if_pos take]; exact Nat.zero_lt_succ _⟩)
    have lock := (x.invariant k).ok.2.2
    rw [(x.invariant k).align,clear,Snoop.next,same,idle] at lock
    exact busy (by simpa using lock)
  obtain ⟨n,lo,go,before⟩ := earliest _ _ arrival
  have absent (j : Nat) (a : t ≤ j) (b : j < n) : ¬Collector.receive z h j := by
    intro yes
    have no := before j a b
    simp [x.cIn,Collector.arrives,pulse,yes] at no
  have take : Collector.receive z h n := by
    apply Classical.byContradiction; intro denied
    simp [x.cIn,Collector.arrives,pulse,denied] at go
  refine ⟨n,lo,take,absent,?_⟩
  rw [Collector.left,Collector.arrives,pulse,if_pos take,Snoop.next,Snoop.next,
    waitingCount lo absent,dec,if_neg busy]
  have pos : 1 ≤ Collector.left z h t := by bv_decide
  rw [BitVec.toNat_sub_of_le pos]
  exact Nat.sub_add_cancel (BitVec.le_def.mp pos)

-- There are exactly k further acceptances, with no uncounted transfers
-- before any of them. Idle is reached immediately after the last one.
def Tail (z : Network) (h : Client) : Nat → Nat → Prop
  | 0, t => Collector.left z h t = 0 ∧ ∀ i, ¬Collector.collecting z h t i
  | k+1, t => (Collector.left z h t).toNat = k+1 ∧ ∃ n ≥ t, Collector.receive z h n ∧
      (∀ j, t ≤ j → j < n → ¬Collector.receive z h j) ∧ Tail z h k (n+1)

theorem collected (u : Units x) (fair : FairC x) (t : Nat) :
    Tail z h (Collector.left z h t).toNat t := by
  generalize eq : (Collector.left z h t).toNat = k
  induction k generalizing t with
  | zero =>
    have clear : Collector.left z h t = 0 := BitVec.eq_of_toNat_eq eq
    exact ⟨clear,fun i live => (x.invariant t).count.nonzero.mpr ⟨i,live⟩ clear⟩
  | succ k ih =>
    have busy : Collector.left z h t ≠ 0 := by intro zero; simp [zero] at eq
    obtain ⟨n,lo,go,none,left⟩ := nextBeat x u fair t busy
    exact ⟨eq,n,lo,go,none,ih _ (by omega)⟩

theorem complete {q : ReservationNet.Files} {i a : Nat} (w : ReservationNet.Watch z q i a)
    (clock : Clock q i) (pins : Pins w) (r : Resources w.net.bc) (fair : FairC w.net.bc)
    (t : Nat) (accepted : fire (z.q w.id t) (z.io w.id t)) :
    ∃ n > t, Collector.receive z w.id n ∧
      charge (Collector.left z w.id n) (Collector.payload z w.id n).1 ∧
      Tail z w.id (if (Collector.payload z w.id n).1.getLsbD 0 then 3 else 0) (n+1) := by
  obtain ⟨n,lo,go,paid⟩ := service w clock pins r fair t accepted
  refine ⟨n,lo,go,paid,?_⟩
  have all := collected w.net.bc r.toUnits fair (n+1)
  rw [Collector.left,Collector.arrives,pulse,if_pos go,Snoop.next,Snoop.next,dec,if_pos paid.1] at all
  cases bit : (Collector.payload z w.id n).1.getLsbD 0 <;> rw [bit] at all <;> exact all

-- Use the same parallel counter history as the memory-order proof.
-- No ownership or instruction-format hypothesis is needed for progress.
theorem parallel {chip : Parallel.Chip} {i a : Nat} (w : ReservationNet.Watch z chip.q i a)
    (boom : chip.b i = true) (pins : Pins w) (r : Resources w.net.bc) (fair : FairC w.net.bc)
    (t : Nat) (accepted : fire (z.q w.id t) (z.io w.id t)) :
    ∃ n > t, Collector.receive z w.id n ∧
      charge (Collector.left z w.id n) (Collector.payload z w.id n).1 ∧
      Tail z w.id (if (Collector.payload z w.id n).1.getLsbD 0 then 3 else 0) (n+1) := by
  apply complete w _ pins r fair t accepted
  intro n
  refine ⟨chip.i n i,?_⟩
  rw [chip.clock]
  simp only [AtomSchedule.tick,AtomStage.pins,boom]

end SailBridge.ProbeFair
