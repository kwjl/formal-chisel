import ProbeFairWB

/-! The BOOM ProbeUnit retries the read/hazard test. A perpetually
repeated hazard check needs a joint opportunity at a sampling edge. -/
noncomputable section
namespace SailBridge.ProbeFair
open NativeSystem Probe FabricRTL
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

def retry (s : PState) := 1 ≤ s.state ∧ s.state ≤ 3

def rank (s : PState) : BitVec 4 :=
  if s.state = 0 then 0
  else if s.state ≤ 3 then 8
  else 11 - s.state

-- The retry loop has one rank. All other stalls keep the same
-- register value, including backpressure after dirty writeback.
theorem step (s : PState) (i : PInputs) (ok : s.state ≤ 10) (busy : s.state ≠ 0) :
    let a := pStep s i
    let o := pOut s i
    rank a ≤ rank s ∧ (rank a = rank s →
      (retry s → (s.state = 1 → o.io_meta_read_valid = 1 ∧
        (i.io_meta_read_ready = 1 → a.state = 2)) ∧
        (s.state = 2 → a.state = 3) ∧
        (s.state = 3 → ¬(i.io_mshr_rdy = 1 ∧ i.io_wb_rdy = 1))) ∧
      (¬retry s →
        (s.state = 5 ∧ o.io_lsu_release_valid = 1 ∧ i.io_lsu_release_ready = 0) ∨
        (s.state = 6 ∧ o.io_rep_valid = 1 ∧ i.io_rep_ready = 0) ∨
        ((s.state = 7 ∨ s.state = 8) ∧ i.io_wb_req_ready = 0) ∨
        (s.state = 9 ∧ o.io_meta_write_valid = 1 ∧ i.io_meta_write_ready = 0))) := by
  simp only [rank,retry,pStep,pStepHW,pOut,pOutHW]
  bv_decide

theorem equal (s a : PState) (ok : s.state ≤ 10) (valid : a.state ≤ 10)
    (same : rank s = rank a) :
    (retry a → retry s) ∧ (¬retry a → s.state = a.state) := by
  simp only [rank,retry] at *
  bv_decide

variable {z : Network} {h : Client} {p : Nat → PState} {pi : Nat → PInputs}
variable (x : ProbeMatch.Path z h p pi)

def po (p : Nat → PState) (pi : Nat → PInputs) (n : Nat) := pOut (p n) (pi n)

structure Resources : Prop extends Units x where
  read : Weak (fun n => (po p pi n).io_meta_read_valid = 1)
    (fun n => (pi n).io_meta_read_ready = 1)
  hazard : Strong (fun n => (p n).state = 3)
    (fun n => (pi n).io_mshr_rdy = 1 ∧ (pi n).io_wb_rdy = 1)
  clean : Strong (fun n => (po p pi n).io_rep_valid = 1 ∧ (x.w n).state = 0)
    (fun n => (x.ci n).auto_out_c_ready = 1)
  lsu : Weak (fun n => (po p pi n).io_lsu_release_valid = 1)
    (fun n => (pi n).io_lsu_release_ready = 1)
  update : Weak (fun n => (po p pi n).io_meta_write_valid = 1)
    (fun n => (pi n).io_meta_write_ready = 1)

include x in
theorem legal (n : Nat) : (p n).state ≤ 10 := by
  induction n with
  | zero =>
    obtain ⟨a,d,_,_,rst,start,_⟩ := x.init
    rw [start]
    simp only [pStep,pStepHW]
    bv_decide
  | succ n ih =>
    rw [x.probe]
    simp only [pStep,pStepHW]
    bv_decide

variable (resources : Resources x)
include resources

theorem available : Often (fun n => (p n).state = 0) := by
  intro t
  apply Classical.byContradiction
  intro never
  have busy (n : Nat) (lo : n ≥ t) : (p n).state ≠ 0 := fun eq => never ⟨n,lo,eq⟩
  obtain ⟨a,start,const⟩ := stable (fun n => (rank (p n)).toNat) t (by
    intro n lo
    dsimp only
    rw [x.probe]
    exact BitVec.le_def.mp (step _ _ (legal x n) (busy n lo)).1)
  have eq (n) (lo : n ≥ a) : rank (p n) = rank (p a) := BitVec.eq_of_toNat_eq (const n lo)
  have fixed (n) (lo : n ≥ a) := equal _ _ (legal x n) (legal x a) (eq n lo)
  have waits (n) (lo : n ≥ a) := (step (p n) (pi n) (legal x n) (busy n (by omega))).2 (by
    rw [←x.probe]
    exact (eq _ (by omega)).trans (eq n lo).symm)
  by_cases loop : retry (p a)
  · have test (n) (lo : n ≥ a) := (waits n lo).1 ((fixed n lo).1 loop)
    have takes : Often (fun n => (p n).state = 3) := by
      intro k
      apply Classical.byContradiction
      intro none
      have only (n : Nat) (lo : n ≥ a+k) : (p n).state = 1 := by
        have seen := (fixed n (by omega)).1 loop
        have two : (p n).state ≠ 2 := by
          intro mid
          apply none
          refine ⟨n+1,by omega,?_⟩
          dsimp only
          rw [x.probe]
          exact (test n (by omega)).2.1 mid
        have three : (p n).state ≠ 3 := fun be => none ⟨n,by omega,be⟩
        unfold retry at seen
        bv_decide
      have ask (n) (lo : n ≥ a+k) := (test n (by omega)).1 (only n lo)
      obtain ⟨n,ge,go⟩ := resources.read (a+k) (fun n lo => (ask n lo).1)
      have bad := only (n+1) (by omega)
      rw [x.probe,(ask n ge).2 go] at bad
      contradiction
    obtain ⟨n,lo,both⟩ := resources.hazard takes a
    exact (test n lo).2.2 both.1 both.2
  have freeze (n) (lo : n ≥ a) := (fixed n lo).2 loop
  have block (n) (lo : n ≥ a) := (waits n lo).2 (by unfold retry; rw [freeze n lo]; exact loop)
  have shape (n) (lo : n ≥ a) :
      ((p a).state = 5 → (po p pi n).io_lsu_release_valid = 1 ∧ (pi n).io_lsu_release_ready = 0) ∧
      ((p a).state = 6 → (po p pi n).io_rep_valid = 1 ∧ (pi n).io_rep_ready = 0) ∧
      ((p a).state = 7 ∨ (p a).state = 8 → (pi n).io_wb_req_ready = 0) ∧
      ((p a).state = 9 → (po p pi n).io_meta_write_valid = 1 ∧ (pi n).io_meta_write_ready = 0) := by
    have stalled := block n lo
    rw [freeze n lo] at stalled
    unfold po
    bv_decide
  rcases block a (Nat.le_refl _) with ⟨v,_⟩|⟨v,_⟩|⟨v,_⟩|⟨v,_⟩
  · apply starved resources.lsu a
    intro n lo
    obtain ⟨yes,no⟩ := (shape n lo).1 v
    exact ⟨yes,by rw [no]; decide⟩
  · have attempts : Often (fun n => (po p pi n).io_rep_valid = 1 ∧ (x.w n).state = 0) := by
      intro k
      obtain ⟨n,lo,w⟩ := writeback x resources.toUnits (a+k)
      exact ⟨n,by omega,((shape n (by omega)).2.1 v).1,w⟩
    obtain ⟨n,lo,⟨_,w⟩,yes⟩ := resources.clean attempts a
    have no := ((shape n lo).2.1 v).2
    rw [((ports x n).2 w).2.2 yes] at no
    contradiction
  · obtain ⟨n,lo,w⟩ := writeback x resources.toUnits a
    have no := (shape n lo).2.2.1 v
    rw [((ports x n).2 w).1] at no
    contradiction
  · apply starved resources.update a
    intro n lo
    obtain ⟨yes,no⟩ := (shape n lo).2.2.2 v
    exact ⟨yes,by rw [no]; decide⟩

end SailBridge.ProbeFair
