import ProbeFair

/-! Follow a probe from the manager through the two B buffers,
controller and writeback, then through both C buffers. -/
noncomputable section
namespace SailBridge.ProbeFair
open NativeSystem FabricRTL ProbeMatch Snoop
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

variable {z : Network} {h : Client} {p : Nat → Probe.PState} {pi : Nat → Probe.PInputs}
variable (x : Path z h p pi)

theorem bound (t : Nat) : (x.bs.held t).length + due (p t) (x.w t) +
    heads (Collector.left z h t) (x.cs.held t) ≤ 1 := by
  apply Nat.le_trans (x.invariant t).bound
  unfold port bit
  split <;> decide

-- A new unsent probe actually finds both B FIFOs empty, regardless
-- of probe progress. This is stronger than eventual ready.
theorem empty (t : Nat) (sent : (z.q h t).b_sent_q = 0) : x.bs.held t = [] := by
  have c := (x.invariant t).bound
  have zero : port (z.q h t) = 0 := by
    unfold port bit
    rw [if_neg (fun yes => absurd (sent.symm.trans yes.2) (by decide))]
    rfl
  rw [zero] at c
  unfold Path.debt at c
  exact List.length_eq_zero_iff.mp (by omega)

-- Once B leaves the FIFO, the obligation moves to the prober or
-- to the first beat of a nonvoluntary writeback. It cannot migrate
-- back to the prober without accepting another B.
theorem issued (r : Resources x) (t : Nat) (take : 0 < (x.bs.get t).length) :
    ∃ n ≥ t, 0 < heads (x.c n).beatsLeft (x.cs.put n) := by
  apply Classical.byContradiction
  intro none
  have carry (n) (lo : n ≥ t) :
      due (p (n+1)) (x.w (n+1)) = due (p n) (x.w n) + (x.bs.get n).length := by
    have c := (x.local_step n (x.invariant n).ok).2.2.2
    have no := Nat.eq_zero_of_not_pos (fun gt => none ⟨n,lo,gt⟩ :
      ¬0 < heads (x.c n).beatsLeft (x.cs.put n))
    omega
  have debt (n) (lo : n ≥ t+1) : 0 < due (p n) (x.w n) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    clear lo
    induction k with
    | zero => rw [Nat.add_zero,carry t (by omega)]; omega
    | succ k ih => rw [Nat.add_succ,carry _ (by omega)]; omega
  have quiet (n) (lo : n ≥ t+1) : x.bs.get n = [] := by
    have a := carry n (by omega)
    have b := bound x (n+1)
    have c := debt n lo
    exact List.length_eq_zero_iff.mp (by omega)
  obtain ⟨a,le,idle⟩ := available x r (t+1)
  obtain ⟨n,ge,free⟩ := writeback x r.toUnits a
  have still : (p n).state = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
    clear ge free
    induction k with
    | zero => exact idle
    | succ k ih =>
      have no := quiet (a+k) (by omega)
      rw [x.bIn] at no
      rw [Nat.add_succ,x.probe]
      have pins := x.pins (a+k)
      have low : (pi (a+k)).io_req_valid = 0 := by
        unfold enqB pulse at no
        split at no
        · contradiction
        next skip =>
          simp only [Probe.connected,Probe.pOut,Probe.pOutHW,Probe.cOut,Probe.cOutHW] at pins skip
          bv_decide -structures
      exact ReservationNet.idle _ _ ih low
  have yes := debt n (by omega)
  simp [due,bit,Snoop.pending,owed,still,free] at yes

section
open Buffers

theorem visible {α : Type} (q : Queue α) (v r : Bool) (d : α) :
    (edge q false v r d).valid = true ↔ items q ≠ [] := by
  obtain ⟨e,p,f,m⟩ := q
  cases e <;> cases p <;> cases f <;> simp [Buffers.edge,items,fifoHW,Buffers.bit,BitVec.ofBool]

theorem shifted {α : Type} (q : Pipe α α) (v r : Bool) (d : α)
    (haveBeat : queued id q ≠ []) (stall : (tick id q v r d).2.1 = []) :
    items (tick id q v r d).2.2.last ≠ [] := by
  let a := edge q.first false v (decide ((items q.last).length < 2)) d
  have step := fifo q.last a.valid r a.data
  change Buffers.send (edge q.last false a.valid r a.data).valid r _ = [] at stall
  change items (edge q.last false a.valid r a.data).next ≠ []
  rw [step.2.2]
  by_cases nil : items q.last = []
  · have first : items q.first ≠ [] := by
      intro no
      simp [queued,nil,no] at haveBeat
    have valid : a.valid = true := (visible _ _ _ _).mpr first
    rw [step.1]; simp [nil,valid]
  have valid := (visible q.last a.valid r a.data).mpr nil
  cases r
  · simp [nil]
  · simp [Buffers.send,valid] at stall

theorem receive {α : Type} (w : Wire α) (fair : Often (fun n => w.r n = true))
    (t : Nat) (full : w.held t ≠ []) : ∃ n ≥ t, 0 < (w.get n).length := by
  apply Classical.byContradiction
  intro none
  have stalled (n) (lo : n ≥ t) : w.get n = [] := List.length_eq_zero_iff.mp
    (Nat.eq_zero_of_not_pos (fun gt => none ⟨n,lo,gt⟩))
  have held (n) (lo : n ≥ t) : w.held n ≠ [] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    clear lo
    induction k with
    | zero => exact full
    | succ k ih =>
      have m := w.move (t+k)
      rw [stalled _ (by omega),List.nil_append] at m
      rw [Nat.add_succ,m]; simp [ih]
  obtain ⟨n,hi,go⟩ := fair (t+1)
  cases n with
  | zero => omega
  | succ n =>
    have last : items (w.s (n+1)).last ≠ [] := by
      rw [w.clock]
      exact shifted _ _ _ _ (held n (by omega)) (stalled n (by omega))
    have empty := stalled (n+1) (by omega)
    simp [Wire.get,Buffers.tick,Buffers.send,go,visible,last] at empty

end

theorem earliest (a : Nat → Nat) (t : Nat) (yes : ∃ n ≥ t, 0 < a n) :
    ∃ n ≥ t, 0 < a n ∧ ∀ m, t ≤ m → m < n → a m = 0 := by
  obtain ⟨n,lo,go⟩ := yes
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases before : ∃ m ≥ t, m < n ∧ 0 < a m
    · obtain ⟨m,start,le,gt⟩ := before
      exact ih m le start gt
    exact ⟨n,lo,go,fun m start le => Nat.eq_zero_of_not_pos
      (fun gt => before ⟨m,start,le,gt⟩)⟩

def FairC := Often (fun n => x.cs.r n = true)

-- Any finite prefix with a charged beat eventually emits such a
-- beat, even with arbitrarily many younger C arrivals.
theorem drain (fair : FairC x) (xs : List Beat) (t : Nat)
    (has : ∃ ys, x.cs.held t = xs ++ ys) (due : 0 < heads (Collector.left z h t) xs) :
    ∃ n ≥ t, 0 < heads (Collector.left z h n) (x.cs.get n) := by
  induction xs generalizing t with
  | nil => simp [heads] at due
  | cons b xs ih =>
    have full : x.cs.held t ≠ [] := by obtain ⟨ys,eq⟩ := has; simp [eq]
    obtain ⟨n,start,go,prior⟩ := earliest _ t (receive x.cs fair t full)
    have keep (k) (lo : t ≤ k) (hi : k ≤ n) :
        Collector.left z h k = Collector.left z h t ∧ ∃ ys, x.cs.held k = (b::xs) ++ ys := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
      clear lo
      induction d with
      | zero => exact ⟨rfl,has⟩
      | succ d h =>
        obtain ⟨l,ys,mem⟩ := h (by omega)
        have empty := List.length_eq_zero_iff.mp (prior (t+d) (by omega) (by omega))
        have motion := x.cs.move (t+d)
        rw [empty,List.nil_append,mem,List.append_assoc] at motion
        rw [Nat.add_succ]
        refine ⟨?_,_,motion⟩
        rw [Collector.left,←x.cIn,empty,Snoop.next,l]
    obtain ⟨eq,ys,mem⟩ := keep n start (Nat.le_refl _)
    have step := x.cs.move n
    rw [mem] at step
    have single : ∃ a, x.cs.get n = [a] := by
      rw [x.cIn,Collector.arrives,pulse] at go ⊢
      split at go
      next yes => exact ⟨_,if_pos yes⟩
      next => contradiction
    obtain ⟨a,pop⟩ := single
    rw [pop,List.singleton_append,List.cons_append,List.cons_append,List.cons.injEq] at step
    obtain ⟨rfl,new⟩ := step
    by_cases hit : charge (Collector.left z h t) a.1
    · exact ⟨n,start,by simp [eq,pop,heads,hit]⟩
    have need : 0 < heads (Collector.left z h (n+1)) xs := by
      rw [Collector.left,←x.cIn,pop,eq,Snoop.next,Snoop.next]
      simpa [heads,hit] using due
    rw [List.append_assoc] at new
    obtain ⟨k,lo,out⟩ := ih (n+1) ⟨_,new⟩ need
    exact ⟨k,by omega,out⟩

theorem returned (fair : FairC x) (t : Nat)
    (sent : 0 < heads (x.c t).beatsLeft (x.cs.put t)) :
    ∃ n ≥ t, 0 < heads (Collector.left z h n) (x.cs.get n) := by
  have walk := Snoop.split (Collector.left z h t) (x.cs.get t) (x.cs.held (t+1))
  rw [x.cs.move,(Snoop.split _ _ _).1, (Snoop.split _ _ _).2,←(x.invariant t).align] at walk
  by_cases yes : 0 < heads (Collector.left z h t) (x.cs.get t)
  · exact ⟨t,Nat.le_refl _,yes⟩
  have inc := walk.2
  have next : 0 < heads (Collector.left z h (t+1)) (x.cs.held (t+1)) := by
    rw [Collector.left,←x.cIn]
    omega
  obtain ⟨k,lo,ok⟩ := drain x fair _ _ ⟨[],(List.append_nil _).symm⟩ next
  exact ⟨k,by omega,ok⟩

end SailBridge.ProbeFair
