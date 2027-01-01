import PrivateHWAttach
import PrivateFIRRTLAttach

/- The immediate bank contains exactly the 119 state fields on which
   the 58 current observations depend. Its next frame includes three
   queue commands in place of the corresponding memory words. -/
namespace CIRCTSSA.Immediate
open BoomFullTrace BoomSoC

theorem agreement (l r : Nat → Nat) : PrivateHW.updated l = PrivateFIRRTL.updated r := by
  rw [PrivateHW.attached, PrivateFIRRTL.attached]
  exact funext fun q => funext (updateEq q)

-- Use the actual private output and immediate update cones inside the
-- 64-hart reset theorem. Deeper banks still use symbolic transitions.
noncomputable def native (extra : Nat → Nat) :=
  step (PrivateBridge.graphHW extra) (PrivateHW.updated extra) supplyHW advanceHW feedHW

noncomputable def reference (extra : Nat → Nat) :=
  step (PrivateBridge.graphRef extra) (PrivateFIRRTL.updated extra) supplyRef advanceRef feedRef

theorem independent64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    trace (native l) BoomFabric.hw a x (i :: xs) =
    trace (reference r) BoomFabric.firrtl b y (i :: xs) := by
  unfold native reference
  rw [PrivateHW.attached, PrivateFIRRTL.attached,
      PrivateBridge.attachedHW, PrivateBridge.attachedRef]
  exact BoomSoC.independent64 a b i hi x y xs

end CIRCTSSA.Immediate
