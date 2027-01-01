import CIRCTDeep
import CIRCTRowLink

/- Tie the raw graph's held memory and reset input to the valuation used
   by the materialized circuit. The final image includes validity masking,
   reset, arbitrary physical noise and the complete ordered write sequence. -/
namespace CIRCTSSA.Deep
open BoomFullTrace
open Private.Route (Context)

theorem oldWord (d : Private.Design) (f : Nat → Nat) (n w : Nat) (x : BitVec w)
    (lo : n < d.base) (sz : d.named.width n = w) (src : BitVec.ofNat w (f n) = x) :
    Private.Row.word d f n = x.toNat := by
  unfold Private.Row.word
  rw [Private.Row.first f n lo, sz, src]

theorem resetWord (d : Private.Design) (f : Nat → Nat) (u : BoomOutputs.Valuation)
    (lo : 28 < d.base) (sz : d.named.width 28 = 1) (src : BitVec.ofNat 1 (f 28) = resetPin u) :
    (Private.Logic.raw d f 28 1).getLsbD 0 = decide (resetPin u = 1) := by
  change (BitVec.ofNat 1 (Private.Row.word d f 28)).getLsbD 0 = _
  rw [oldWord d f 28 1 (resetPin u) lo sz src]
  rcases BitVec.eq_zero_or_eq_one (resetPin u) with h|h <;> rw [h] <;> rfl

theorem physical {run : (Nat → Nat) → Circuit} {j : Index} {packet : Context → Nat}
    (linked : Connected run j packet) (extra : Nat → Nat) (q : RawState) (i : Stimulus)
    (noise : Payload) (s : BoomSRAM.Shape) (edge old : Nat) (clear : Bool) (cmd : Nat)
    (shape : s = (slots.get j).1)
    (driver : edge = (Memory.packet s old clear cmd).apply old)
    (prior : old = (s.pack (BoomSRAM.image (q.2 j))).toNat)
    (reset : clear = decide (resetPin i.1 = 1)) (command : cmd = packet (current extra q i)) :
    edge = (s.pack (BoomSRAM.image ((physicalStep (run extra) q i noise).2.2 j))).toNat := by
  rw [driver, prior, reset, command, shape]
  exact (linked extra q i noise).2

end CIRCTSSA.Deep
