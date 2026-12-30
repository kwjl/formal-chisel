import ReservationProgress

/-! Progress of BOOM's writeback machine, including the two cycles
between the last accepted read and its arrival in the buffer. -/
noncomputable section
namespace SailBridge.ProbeFair
open NativeSystem Probe FabricRTL
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

-- Weak fairness for an offer held continuously. The receiver can
-- stall for arbitrarily many clocks before accepting it.
def Weak (v r : Nat → Prop) :=
  ∀ t, (∀ n ≥ t, v n) → ∃ n ≥ t, r n

def Often (v : Nat → Prop) := ∀ t, ∃ n ≥ t, v n

-- A single opportunity under recurrent offers, used for the
-- non-persistent hazard and arbitration tests.
def Strong (v r : Nat → Prop) :=
  Often v → Often (fun n => v n ∧ r n)

theorem stable (f : Nat → Nat) (t : Nat) (falls : ∀ n ≥ t, f (n+1) ≤ f n) :
    ∃ u ≥ t, ∀ n ≥ u, f n = f u := by
  suffices ∀ k a, t ≤ a → f a ≤ k → ∃ u ≥ t, ∀ n ≥ u, f n = f u from
    this _ t (Nat.le_refl _) (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a start bound
    by_cases drop : ∃ m ≥ a, f m < f a
    · obtain ⟨m,le,less⟩ := drop
      exact ih (f m) (by omega) m (by omega) (Nat.le_refl _)
    refine ⟨a,start,?_⟩
    intro n le
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.add_succ]
      exact Nat.le_antisymm (Nat.le_trans (falls (a+d) (by omega)) (Nat.le_of_eq (ih (by omega))))
        (Nat.le_of_not_lt (fun small => drop ⟨_,by omega,small⟩))

-- A count of four means the last issued beat is still in flight.
-- This does not follow from Probe.well in isolation.
def primed (s : WState) :=
  s.state ≤ 4 ∧ (s.state = 1 → s.data_req_cnt = 4 →
    s.r1_data_req_fired = 1 ∨ s.r2_data_req_fired = 1)

theorem fill (s : WState) (i : WInputs) (ok : well s) (p : primed s) :
    primed (wStep s i) := by
  simp only [well,received,pending,primed,wStep,wStepHW] at *
  bv_decide

def debt (s : WState) : BitVec 5 :=
  if s.state = 0 then 0
  else if s.state = 1 then
    if s.data_req_cnt = 4 then (if s.r1_data_req_fired = 1 then 9 else 8)
    else 13 - s.data_req_cnt.zeroExtend 5
  else if s.state = 2 then 7
  else if s.state = 3 then 6 - s.data_req_cnt.zeroExtend 5
  else if s.acked = 1 then 1 else 2

theorem draining (s : WState) (i : WInputs) (ok : well s) (p : primed s)
    (active : s.state ≠ 0) :
    let n := wStep s i
    let o := wOut s i
    debt n ≤ debt s ∧ (debt n = debt s →
      (o.io_data_req_valid = 1 ∧ ¬(i.io_data_req_ready = 1 ∧ i.io_meta_read_ready = 1)) ∨
      (o.io_lsu_release_valid = 1 ∧ i.io_lsu_release_ready = 0) ∨
      (o.io_release_valid = 1 ∧ i.io_release_ready = 0) ∨
      (s.state = 4 ∧ s.acked = 0 ∧ i.io_mem_grant = 0)) := by
  simp only [well,received,pending,primed,debt,wStep,wStepHW,wOut,wOutHW] at *
  bv_decide

-- Stable rank entails the same stalled resource on every edge.
theorem stuck (s : WState) (i : WInputs) (ok : well s) (p : primed s)
    (active : s.state ≠ 0) (held : debt (wStep s i) = debt s) :
    let o := wOut s i
    (10 ≤ debt s → o.io_data_req_valid = 1 ∧ ¬(i.io_data_req_ready = 1 ∧ i.io_meta_read_ready = 1)) ∧
    (debt s = 7 → o.io_lsu_release_valid = 1 ∧ i.io_lsu_release_ready = 0) ∧
    (3 ≤ debt s → debt s ≤ 6 → o.io_release_valid = 1 ∧ i.io_release_ready = 0) ∧
    (debt s = 2 → s.state = 4 ∧ s.acked = 0 ∧ i.io_mem_grant = 0) ∧
    (10 ≤ debt s ∨ debt s = 7 ∨ (3 ≤ debt s ∧ debt s ≤ 6) ∨ debt s = 2) := by
  have := (draining s i ok p active).2 held
  clear held
  simp only [well,received,pending,primed,debt,wOut,wOutHW] at *
  bv_decide

variable {z : Network} {h : Client} {p : Nat → PState} {pi : Nat → PInputs}
variable (x : ProbeMatch.Path z h p pi)
def wo (n : Nat) := wOut (x.w n) (x.wi n)

structure Units : Prop where
  fetch : Weak (fun n => (wo x n).io_data_req_valid = 1)
    (fun n => (x.wi n).io_data_req_ready = 1 ∧ (x.wi n).io_meta_read_ready = 1)
  notify : Weak (fun n => (wo x n).io_lsu_release_valid = 1)
    (fun n => (x.wi n).io_lsu_release_ready = 1)
  beat : Weak (fun n => (wo x n).io_release_valid = 1)
    (fun n => (x.ci n).auto_out_c_ready = 1)
  grant : Weak (fun n => (x.w n).state = 4 ∧ (x.w n).acked = 0)
    (fun n => (x.wi n).io_mem_grant = 1)

theorem history (n : Nat) : primed (x.w n) := by
  induction n with
  | zero =>
    obtain ⟨a,d,_,rst,_,_,start,_⟩ := x.init
    rw [start]
    simp only [primed,wStep,wStepHW]
    bv_decide
  | succ n ih =>
    rw [(x.clock n).1]
    exact fill _ _ (x.invariant n).ok.1 ih

-- Consequences of the concrete controller, prober and writeback
-- wiring. A nonzero C lock can never belong to a clean reply.
theorem ports (n : Nat) :
    (x.wi n).io_release_ready = (x.ci n).auto_out_c_ready ∧
    ((x.w n).state = 0 → (pi n).io_wb_req_ready = 1 ∧ (pi n).io_wb_rdy = 1 ∧
      ((x.ci n).auto_out_c_ready = 1 → (pi n).io_rep_ready = 1)) := by
  have pins := x.pins n
  have lock := (x.invariant n).ok.2
  simp only [connected,cOut,cOutHW,wOut,wOutHW] at pins
  simp only [locked] at lock
  bv_decide -structures

theorem starved {v r : Nat → Prop} (fair : Weak v r) (t : Nat)
    (blocked : ∀ n ≥ t, v n ∧ ¬ r n) : False := by
  obtain ⟨n,hi,yes⟩ := fair t (fun m lo => (blocked m lo).1)
  exact (blocked n hi).2 yes

theorem writeback (u : Units x) : Often (fun n => (x.w n).state = 0) := by
  intro t
  apply Classical.byContradiction
  intro never
  have busy (n : Nat) (lo : n ≥ t) : (x.w n).state ≠ 0 := fun eq => never ⟨n,lo,eq⟩
  obtain ⟨a,start,const⟩ := stable (fun n => (debt (x.w n)).toNat) t (by
    intro n lo
    dsimp only
    rw [(x.clock n).1]
    exact BitVec.le_def.mp (draining _ _ (x.invariant n).ok.1 (history x n) (busy n lo)).1)
  have eq (n) (lo : n ≥ a) : debt (x.w n) = debt (x.w a) := BitVec.eq_of_toNat_eq (const n lo)
  have waits (n) (lo : n ≥ a) := stuck (x.w n) (x.wi n)
    (x.invariant n).ok.1 (history x n) (busy n (by omega)) (by
      rw [←(x.clock n).1]
      exact (eq _ (by omega)).trans (eq n lo).symm)
  rcases (waits a (Nat.le_refl _)).2.2.2.2 with read | lsu | send | grant
  · exact starved u.fetch a (fun n lo => (waits n lo).1 (by rw [eq n lo]; exact read))
  · apply starved u.notify a
    intro n lo
    have no := (waits n lo).2.1 ((eq n lo).trans lsu)
    exact ⟨no.1,by rw [no.2]; decide⟩
  · apply starved u.beat a
    intro n lo
    have no := (waits n lo).2.2.1 (by rw [eq n lo]; exact send.1) (by rw [eq n lo]; exact send.2)
    exact ⟨no.1,by rw [←(ports x n).1,no.2]; decide⟩
  · apply starved u.grant a
    intro n lo
    have no := (waits n lo).2.2.2.1 ((eq n lo).trans grant)
    exact ⟨⟨no.1,no.2.1⟩,by rw [no.2.2]; decide⟩

end SailBridge.ProbeFair
