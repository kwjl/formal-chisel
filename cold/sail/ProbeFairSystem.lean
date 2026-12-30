import ProbeFairPath

/-! Connect the local service proof to the manager's client contract
and follow an issued B to a charged C beat at the collector. -/
noncomputable section
namespace SailBridge.ProbeFair
open NativeSystem FabricRTL ProbeMatch Snoop
open ReservationNet
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

variable {z : Network} {q : Files} {h x : Nat}
variable (w : Watch z q h x)

structure Pins : Prop where
  tail : ∀ t, w.net.bc.bs.r t = (down w t == 1)
  head : ∀ t, (z.io w.id t).b_ready =
    BitVec.ofBool (decide ((Buffers.items (w.net.bc.bs.s t).first).length < 2))

theorem flow (pins : Pins w) (r : Resources w.net.bc) : Flow w :=
  ⟨pins.tail,pins.head,available _ r⟩

theorem immediate (pins : Pins w) (t : Nat) (unsent : (z.q w.id t).b_sent_q = 0) :
    (z.io w.id t).b_ready = 1 := by
  have none := empty w.net.bc t unsent
  simp only [Wire.held,Buffers.queued,List.append_eq_nil_iff,List.map_eq_nil_iff] at none
  rw [pins.head,none.2]
  rfl

-- Any BOOM stage-two pins can drive the counter. No ticket,
-- ordering, command, or ownership contract on the CPU is used.
def Clock (q : Files) (h : Nat) :=
  ∀ n, ∃ i, q (n+1) h = (AtomCounter.step true (q n h) (AtomStage.stage true (q n h) i).bus).1

theorem unblock (clock : Clock q h) (r : Resources w.net.bc) :
    Often (fun n => down w n = 1) := by
  intro n
  obtain ⟨a,lo,idle⟩ := available _ r n
  apply Classical.byContradiction
  intro stall
  have live (k) (ge : k ≥ a) (off : (w.c.p k).state = 0) : AtomCounter.valid (q k h) := by
    apply Classical.byContradiction
    intro invalid
    refine stall ⟨k,by omega,ReservationNet.gate _ _ ?_ ?_⟩
    · rw [w.count]
      unfold AtomCounter.valid at invalid
      bv_decide
    rw [(w.net.bc.pins k).2.2.1]
    exact ReservationNet.ready _ _ off
  have quiet (k) (ge : k ≥ a) : (w.c.p k).state = 0 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
    clear ge
    induction d with
    | zero => exact idle
    | succ d ih =>
      rw [Nat.add_succ]
      exact nextIdle w (live _ (by omega) ih) ih
  have falls (k) (ge : k ≥ a) : (q (k+1) h).count.toNat < (q k h).count.toNat := by
    obtain ⟨i,step⟩ := clock k
    have before := live k ge (quiet k ge)
    have after := live (k+1) (by omega) (quiet _ (by omega))
    rw [step] at after ⊢
    rw [(AtomCounter.countdown _ _ _ before (AtomStage.coherentCuts _ _ i) after).1,
        ←BitVec.lt_def]
    unfold AtomCounter.valid at before
    bv_decide
  obtain ⟨t,ge,constant⟩ := stable (fun k => (q k h).count.toNat) a
    (fun k lo => Nat.le_of_lt (falls k lo))
  exact Nat.ne_of_lt (falls t ge) (constant _ (by omega))

theorem service (clock : Clock q h) (pins : Pins w) (r : Resources w.net.bc) (fair : FairC w.net.bc)
    (t : Nat) (accepted : fire (z.q w.id t) (z.io w.id t)) :
    ∃ n > t, Collector.receive z w.id n ∧
      charge (Collector.left z w.id n) (Collector.payload z w.id n).1 := by
  let y := w.net.bc
  have off := (((Ports.rules _ _ 0).2 (z.trace.run w.id t).1).1.mp accepted.1).2
  have old : y.bs.get t = [] := by
    unfold Wire.get Buffers.tick Buffers.send
    dsimp only
    split
    next yes =>
      have present := (visible _ _ _ _).mp (Bool.and_eq_true_iff.mp yes).1
      have empty := empty y t off
      simp only [Wire.held,Buffers.queued,List.append_eq_nil_iff] at empty
      exact (present empty.1).elim
    next => rfl
  have full : y.bs.held (t+1) ≠ [] := by
    have m := y.bs.move t
    rw [old,List.nil_append,y.bOut,ProbeMatch.send,pulse,if_pos accepted] at m
    simp [m]
  have read : Often (fun n => y.bs.r n = true) := by
    intro n
    obtain ⟨k,ge,ok⟩ := unblock w clock r n
    refine ⟨k,by omega,?_⟩
    change w.net.bc.bs.r k = true
    rw [pins.tail,ok]
    rfl
  obtain ⟨a,lo,entry⟩ := receive _ read _ full
  obtain ⟨b,ge,sent⟩ := issued _ r _ entry
  obtain ⟨n,hi,paid⟩ := returned _ fair _ sent
  rw [y.cIn,Collector.arrives,pulse] at paid
  split at paid
  next take =>
    refine ⟨n,by omega,take,?_⟩
    apply Classical.byContradiction; intro bad
    simp [heads,bad] at paid
  next => contradiction

-- For the remaining client obligations we need only the manager
-- ready pin. Initial B FIFO emptiness follows from the debt invariant.
theorem retirement (pins : Pins w)
    (other : ∀ g, g ≠ w.id → Offers z g) (clients : External.Remaining z)
    {mem : Cache.Trace} {schedule} (svc : External.Service mem schedule)
    (ram : z.ram = mem.axi) (g : Client) (j : Id) (t : Nat) :
    ∃ n ≥ t, (z.x g n j).state_q = 0 := by
    apply External.progress svc z ram _ g j t
    refine ⟨clients,?_⟩
    intro client n waiting
    by_cases same : client = w.id
    · subst client
      exact ⟨n,Nat.le_refl _,immediate w pins n (waiting _ (Nat.le_refl _)).2⟩
    exact other client same n waiting

end SailBridge.ProbeFair
