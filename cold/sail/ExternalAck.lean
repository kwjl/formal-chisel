import Lean.Elab.Term
import ExternalService

/-! Independent AW and W rings. Derive the per-transfer B reply
contract from weak selection of persistently completed writes. -/
namespace SailBridge.External
open NativeSystem AXI AXI.Memory
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

-- The product's AW and W proofs take a record containing R and B
-- liveness as well as readiness, but actually use only one field.
-- Re-type the argument with just that field and check the resulting
-- proof in Lean. Any other use of the record will fail kernel checking.
open Lean Elab Term in
elab "ready_only " service:ident " using " accessor:ident : term => do
  let .thmInfo proof ← getConstInfo (← resolveGlobalConstNoOverload service)
    | throwError "expected service theorem"
  let .lam n ty (.lam a _ body bi) bn := proof.value | throwError "unexpected arguments"
  let field ← resolveGlobalConstNoOverload accessor
  let .forallE _ _ (.forallE _ _ premise _) _ := (← getConstInfo field).type
    | throwError "unexpected projection"
  let rewritten := body.replace fun e =>
    if e.isAppOfArity field 2 then some e.appArg! else none
  return .lam n ty (.lam a (premise.lowerLooseBVars 1 1) rewritten bi) bn

theorem addressReady : ∀ x : Trace,
    Responsive (fun t => io_aw_valid (x.s t) (x.i t)) (fun t => (x.i t).io_aw_ready) →
    ∀ t : Nat, pushW (x.s t) (x.i t) →
    ∃ n > t, popA (x.s n) (x.i n) ∧ aw (x.s n) (x.i n) = slot (x.s t) (x.i t) :=
  ready_only aw_service using Fair.awReady

theorem dataReady : ∀ x : Trace,
    Responsive (fun t => io_w_valid (x.s t) (x.i t)) (fun t => (x.i t).io_w_ready) →
    ∀ t : Nat, pushW (x.s t) (x.i t) →
    ∃ n > t, popW (x.s n) (x.i n) ∧ w (x.s n) (x.i n) = slot (x.s t) (x.i t) :=
  ready_only w_service using Fair.wReady

def eligibleB (x : Cache.Trace) (n : Nat) (j : ID) :=
  testBit (x.mem n).live j ∧ testBit (x.mem n).writing j ∧
    testBit (x.mem n).done j = false ∧ testBit (x.mem n).addr_sent j ∧
    testBit (x.mem n).data_sent j

structure WriteService (x : Cache.Trace) : Prop where
  address : Responsive (fun t => io_aw_valid (x.mem t) (x.i t)) (fun t => (x.i t).io_aw_ready)
  data : Responsive (fun t => io_w_valid (x.mem t) (x.i t)) (fun t => (x.i t).io_w_ready)
  ack : ∀ j t, (∀ n ≥ t, eligibleB x n j) →
    ∃ n ≥ t, (x.i n).io_b_valid ∧ (x.i n).io_b_bits_id = j.setWidth 4

variable {x : Cache.Trace} {j : ID}

theorem staysSent {a n : Nat} {d : Bool} (before : a < n)
    (live : ∀ m ≥ a, testBit (x.mem m).live j)
    (go : marked (x.mem a) (x.i a) d j) :
    testBit (if d then (x.mem n).data_sent else (x.mem n).addr_sent) j := by
  induction before with
  | refl =>
    rw [x.memStep,marks_step _ _ _ d (x.running _)]
    simp [go]
  | @step n gt ih =>
    change a < n at gt
    rw [x.memStep,marks_step _ _ _ d (x.running _)]
    simp [no_reuse _ (x.i n) _ (live n (by omega)),ih]

-- Start at either transfer. If B never arrives the ID remains live.
-- Both rings eventually serve this allocation, even if their grants
-- are separated by arbitrarily many unrelated requests.
theorem answered (ready : WriteService x) (t : Nat) {d : Bool}
    (head : AXI.Memory.Pending (x.mem t) true d j) :
    ∃ n > t, (x.i n).io_b_valid ∧ (x.i n).io_b_bits_id = j.setWidth 4 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,lt,go,hold⟩ := x.origin t j head.live
  have active (n : Nat) (ge : t ≤ n) :
      testBit (x.mem n).live j ∧ testBit (x.mem n).writing j ∧ testBit (x.mem n).done j = false := by
    induction ge with
    | refl => exact ⟨head.live,head.kind,head.waiting⟩
    | @step n ge ih =>
      change t ≤ n at ge
      have keep := not_released (i := x.i n) (reachable_safe (x.memReached n)) ih.2.2
      have rd : takeR (x.mem n) (x.i n) j = false := by
        apply Bool.eq_false_iff.mpr
        intro r
        have k := (read_guard _ _ _ r).2.2.1
        simp [ih.2.1] at k
      have wr : takeB (x.mem n) (x.i n) j = false := by
        apply Bool.eq_false_iff.mpr
        intro b
        by_cases first : n = t
        · subst n
          have pair := (write_guard _ _ _ b).2.2.2
          have miss := head.unsent
          cases d
          · exact Bool.noConfusion (miss.symm.trans pair.1)
          · exact Bool.noConfusion (miss.symm.trans pair.2.1)
        exact no ⟨n,by omega,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1,
          (write_guard _ _ _ b).1⟩
      rw [x.memStep,live_step _ _ _ (x.running n),writing_step _ _ _ (x.running n),
        done_step _ _ _ (x.running n)]
      simp [keep,ih.1,ih.2.1,ih.2.2,rd,wr,no_reuse _ (x.i n) _ ih.1]
  have live (n : Nat) (lo : a < n) : testBit (x.mem n).live j := by
    by_cases after : t ≤ n
    · exact (active n after).1
    exact (driven x lo go (fun m l h => hold m l (by omega))).1
  have tagged := stable_tag (x.held j (a+1) t lt hold) (live _ (by omega))
  have kind := tagged.2.2
  rw [head.kind,x.memStep,writing_step _ _ _ (x.running a),if_pos go] at kind
  have start : pushW (x.mem a) (x.i a) :=
    Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp go).1,kind.symm⟩
  have id := beq_iff_eq.mp (Bool.and_eq_true_iff.mp go).2
  obtain ⟨u,au,addr,aid⟩ := addressReady x.axi ready.address a start
  obtain ⟨v,av,data,did⟩ := dataReady x.axi ready.data a start
  change aw (x.mem u) (x.i u) = slot (x.mem a) (x.i a) at aid
  change w (x.mem v) (x.i v) = slot (x.mem a) (x.i a) at did
  change popA (x.mem u) (x.i u) = true at addr
  change popW (x.mem v) (x.i v) = true at data
  obtain ⟨n,ge,h⟩ := ready.ack j (max (t+1) (max u v + 1)) (by
    intro m gm
    obtain ⟨l,k,openID⟩ := active m (by omega)
    exact ⟨l,k,openID,
      staysSent (a := u) (d := false) (by omega) (fun b h => live b (by omega))
        (by simp [marked,addr,id.trans aid.symm]),
      staysSent (a := v) (d := true) (by omega) (fun b h => live b (by omega))
        (by simp [marked,data,id.trans did.symm])⟩)
  exact no ⟨n,by omega,h⟩

end SailBridge.External
