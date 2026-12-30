import AdvanceSail
import ProvenanceHistory

/-! Two independently clocked pipelines running the same integer image.
Compare committed physical reads at equal retirement counts. -/
namespace SailBridge
open Sequence Retirement

theorem commonRegisters {prog : Image} {u : Whole.Stream} {d : Connected.Design}
    {n k : Nat} (life : Lifetime.Valid u n)
    (decode : Lifetime.alignedCode prog u 0 (Whole.start (d.base.signExtend 64)) (Whole.frames n))
    (fetch : Connected.Inputs d prog)
    (initial : ∀ r : Operands.Reg, u.file (r.zeroExtend 7) = RocketOperands.read d.f r)
    (rank : (Whole.scan u 0 (Whole.start (d.base.signExtend 64)) (Whole.frames n)).cursor.n =
      Reach.count d.seed (Connected.bus d) 0 k) :
    let out := Whole.scan u 0 (Whole.start (d.base.signExtend 64)) (Whole.frames n)
    ∀ r, Whole.file u n (out.cursor.tags r) =
      RocketOperands.read (Reach.Recovery.stateAt d.seed d.u d.f d.old d.resp (k+3)).rf r := by
  have image := Connected.fetched fetch 0 k
  rw [(Connected.waiting fetch).2] at image
  have empty : Reach.empty d.seed :=
    ⟨d.init.2.1,fun m => d.init.2.2.1 m.1,d.init.2.2.2⟩
  exact Whole.agreeRocket (Lifetime.derived life decode) d.seed d.u empty fetch.free
    d.f d.old d.resp k image initial rank

-- Move both proof boundaries upstream. BOOM's free-list transition
-- supplies the tag exclusions, and Rocket's fetch path supplies PC order.
theorem allocatedAgreement {prog : Image} {u : Whole.Stream} {d : Connected.Design}
    {n k : Nat} {x : Provenance.Clock} {frontend : Advance.Frontend}
    (alloc : Provenance.Inputs x u n)
    (code : Provenance.program x prog u 0 (Whole.start (d.base.signExtend 64)) (Whole.frames n))
    (fetch : Advance.Boundary d frontend prog)
    (initial : ∀ r : Operands.Reg, u.file (r.zeroExtend 7) = RocketOperands.read d.f r)
    (rank : (Whole.scan u 0 (Whole.start (d.base.signExtend 64)) (Whole.frames n)).cursor.n =
      Reach.count d.seed (Connected.bus d) 0 k) :
    let out := Whole.scan u 0 (Whole.start (d.base.signExtend 64)) (Whole.frames n)
    ∀ r, Whole.file u n (out.cursor.tags r) =
      RocketOperands.read (Reach.Recovery.stateAt d.seed d.u d.f d.old d.resp (k+3)).rf r := by
  obtain ⟨valid,aligned⟩ := Provenance.derive alloc code
  exact commonRegisters valid aligned (Advance.close fetch) initial rank

end SailBridge
