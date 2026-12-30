import ExternalRead
import ExternalStall

/-! A continuously occupied external response slot needs an eventual
selection. The model can otherwise stall or select any of the eight IDs.
The generated controller's guard must match both selected beats. -/
namespace SailBridge.External
open NativeSystem AXI AXI.Memory
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Visits (x : Cache.Trace) (schedule : Nat → Option ID) :=
  ∀ j a, (∀ n ≥ a, bank x n j ≠ none) → ∃ n ≥ a, schedule n = some j

structure OpenRead (x : Cache.Trace) (j : ID) (t : Nat) (b : Block) : Prop where
  live : testBit (x.mem t).live j
  kind : testBit (x.mem t).writing j = false
  sent : testBit (x.mem t).addr_sent j
  waiting : testBit (x.mem t).done j = false
  slot : bank x t j = some b

variable {x : Cache.Trace} {j : ID} {t : Nat} {v : Block} {schedule : Nat → Option ID}

theorem opened (fire : popR (x.mem t) (x.i t)) :
    let k := ar (x.mem t) (x.i t)
    OpenRead x k (t+1) ⟨backing x t (Cache.sector (io_ar_bits_addr (x.mem t) (x.i t))),false⟩ := by
  intro k
  have a := (selected_heads (x.i t) (reachable_rings (x.memReached t))).1
    (Bool.and_eq_true_iff.mp fire).1
  have hold := not_released (i := x.i t) (reachable_safe (x.memReached t)) a.waiting
  have notR : takeR (x.mem t) (x.i t) k = false := by
    apply Bool.eq_false_iff.mpr
    intro r
    exact Bool.noConfusion (a.unsent.symm.trans (read_guard _ _ _ r).2.2.2.1)
  have notB : takeB (x.mem t) (x.i t) k = false :=
    Bool.eq_false_iff.mpr fun b => Bool.noConfusion (a.kind.symm.trans (write_guard _ _ _ b).2.2.1)
  have go : accept (x.mem t) (x.i t) k := by simp [accept,k,fire]
  constructor
  · rw [x.memStep,live_step _ _ _ (x.running _)]
    simp [k,hold,a.live]
  · rw [x.memStep,writing_step _ _ _ (x.running _),no_reuse _ _ _ a.live]
    exact a.kind
  · exact (sent _ _ _ a.live a.kind).1.trans (by rw [go]; rfl)
  · rw [x.memStep,done_step _ _ _ (x.running _),notB,notR]
    simp [k,a.waiting]
  · rw [bank]; simp [go]

theorem selectedBeat (wire : Wired x schedule) (q : OpenRead x j t v) (hit : schedule t = some j) :
    takeR (x.mem t) (x.i t) j := by
  have val := wire t
  simp only [pins,hit,respond,q.slot,R.mk.injEq] at val
  have id : r (x.mem t) (x.i t) = j := by
    rw [r,val.2.1]
    unfold ID at *
    bv_decide
  simp [takeR,match_r,val.1,val.2.1,id,q.live,q.kind,q.sent,q.waiting]

theorem remains (q : OpenRead x j t v)
    (unfinished : (takeR (x.mem t) (x.i t) j && (x.i t).io_r_bits_last) = false)
    {w : Block} (next : (if takeR (x.mem t) (x.i t) j then advance (some v) else some v) = some w) :
    OpenRead x j (t+1) w := by
  have hold := not_released (i := x.i t) (reachable_safe (x.memReached t)) q.waiting
  have notB : takeB (x.mem t) (x.i t) j = false :=
    Bool.eq_false_iff.mpr fun b => Bool.noConfusion (q.kind.symm.trans (write_guard _ _ _ b).2.2.1)
  obtain ⟨eq,unique⟩ := sent x t j q.live q.kind
  have old : accept (x.mem t) (x.i t) j = false :=
    Bool.eq_false_iff.mpr fun r => Bool.noConfusion ((unique r).symm.trans q.sent)
  constructor
  · rw [x.memStep,live_step _ _ _ (x.running _)]
    simp [hold,q.live]
  · rw [x.memStep,writing_step _ _ _ (x.running _),no_reuse _ _ _ q.live]
    exact q.kind
  · simp [eq,q.sent]
  · rw [x.memStep,done_step _ _ _ (x.running _),notB,unfinished]
    simp [q.waiting]
  · rw [bank]; simpa only [old,Bool.false_eq_true,if_false,q.slot] using next

-- First acceptance, independent of the initial delay or competing IDs.
theorem eventualBeat (wire : Wired x schedule) (visits : Visits x schedule)
    (q : OpenRead x j t v) :
    ∃ n ≥ t, OpenRead x j n v ∧ takeR (x.mem n) (x.i n) j := by
  apply Classical.byContradiction
  intro never
  have all (n : Nat) (ge : t ≤ n) : OpenRead x j n v := by
    induction ge with
    | refl => exact q
    | @step n ge ih =>
      have stall : takeR (x.mem n) (x.i n) j = false :=
        Bool.eq_false_iff.mpr fun h => never ⟨n,ge,ih,h⟩
      exact remains ih (by simp [stall]) (by simp [stall])
  obtain ⟨n,ge,chosen⟩ := visits j t fun k g => by rw [(all k g).slot]; simp
  exact never ⟨n,ge,all n ge,selectedBeat wire (all n ge) chosen⟩

theorem readReply (wire : Wired x schedule) (visits : Visits x schedule)
    (a : Nat) (arFire : popR (x.mem a) (x.i a)) :
    ∃ n > a, (x.i n).io_r_valid ∧ (x.i n).io_r_bits_last ∧
      (x.i n).io_r_bits_id = io_ar_bits_id (x.mem a) (x.i a) := by
  obtain ⟨l,al,lo,fire⟩ := eventualBeat wire visits (opened arFire)
  have first := (serve wire fire lo.slot).1
  have hi := remains lo (by simp [first]) (w := ⟨_,true⟩) (by rw [if_pos fire]; rfl)
  obtain ⟨n,ln,last,take⟩ := eventualBeat wire visits hi
  exact ⟨n,by omega,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp take).1).1,
    (serve wire take last.slot).1,(read_guard _ _ _ take).1⟩

end SailBridge.External
