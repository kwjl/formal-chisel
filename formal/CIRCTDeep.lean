import CIRCTStore
import Grouphw
import Groupfirrtl

/- One graph valuation feeds observation, the immediate registers and
   every further feedback cone. The complete next frame contains the
   ordered memory commands, not old RAM contents. BoomFullTrace.fire
   inserts the visible RAM image before evaluating the next frame. -/
namespace CIRCTSSA.Deep
open BoomFullTrace BoomSoC
open Private.Route (Context)
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def inputs (extra : Nat → Nat) (q : State) (i : Drive) : Context :=
  ⟨q.1, i.1, (q.2.1, i.2.1), q.2.2, extra⟩

noncomputable def native (extra : Nat → Nat) : Circuit := fun q i =>
  let c := inputs extra q i
  (PrivateHW.sample c, (PrivateHW.immediate c, PrivateHW.supply c),
    PrivateHW.advance c, PrivateHW.feed c)

noncomputable def reference (extra : Nat → Nat) : Circuit := fun q i =>
  let c := inputs extra q i
  (PrivateFIRRTL.sample c, (PrivateFIRRTL.immediate c, PrivateFIRRTL.supply c),
    PrivateFIRRTL.advance c, PrivateFIRRTL.feed c)

theorem nativeEq (extra : Nat → Nat) : native extra = BoomFullTrace.native := by
  funext q i
  simp only [native, PrivateHW.sampleEq, PrivateHW.immediateEq, PrivateHW.supplyEq,
    PrivateHW.advanceEq, PrivateHW.feedEq]
  rfl

theorem referenceEq (extra : Nat → Nat) : reference extra = BoomFullTrace.reference := by
  funext q i
  simp only [reference, PrivateFIRRTL.sampleEq, PrivateFIRRTL.immediateEq, PrivateFIRRTL.supplyEq,
    PrivateFIRRTL.advanceEq, PrivateFIRRTL.feedEq]
  rfl

theorem agreement (l r : Nat → Nat) : native l = reference r := by
  rw [nativeEq, referenceEq, transition]

theorem independent64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    trace (native l) BoomFabric.hw a x (i :: xs) =
    trace (reference r) BoomFabric.firrtl b y (i :: xs) := by
  rw [nativeEq, referenceEq]
  exact BoomSoC.independent64 a b i hi x y xs

theorem source64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    sourceTrace (native l) (BoomFabric.raw.graph BoomFabric.source) a x (i :: xs) =
    sourceTrace (reference r) (BoomFabric.rawRef.graph BoomFabric.reference) b y (i :: xs) := by
  rw [nativeEq, referenceEq]
  exact BoomSoC.sourceIndependent64 a b i hi x y xs

end CIRCTSSA.Deep

namespace CIRCTSSA.Deep
open BoomFullTrace BoomSoC
open Private.Route (Context)

-- Commands belong to the current materialized frame. The payload seen by
-- the next read comes from the validity-masked physical SRAM, including
-- arbitrary noise, reset and same-address writer priority.
def current (extra : Nat → Nat) (q : RawState) (i : Stimulus) :=
  inputs extra (materialize q.1 (visible q.2)) (i.1, i.2, fun _ _ => 0)

def Connected (run : (Nat → Nat) → Circuit) (j : Index) (packet : Context → Nat) : Prop :=
  ∀ (extra : Nat → Nat) (q : RawState) (i : Stimulus) (noise : Payload),
    let spec := slots.get j
    let old := (spec.1.pack (BoomSRAM.image (q.2 j))).toNat
    let cmd := packet (current extra q i)
    spec.2 (fire (run extra) q i).2 = cmd ∧
    (Memory.packet spec.1 old (decide (resetPin i.1 = 1)) cmd).apply old =
      (spec.1.pack (BoomSRAM.image ((physicalStep (run extra) q i noise).2.2 j))).toNat

theorem connect {run : (Nat → Nat) → Circuit} {j : Index} {packet : Context → Nat}
    (read : ∀ extra q i, (slots.get j).2 (fire (run extra) q i).2 = packet (current extra q i)) :
    Connected run j packet := by
  intro extra q i noise spec old cmd
  have h := read extra q i
  exact ⟨h, by unfold cmd; rw [← h]; exact Memory.physicalPacket (run extra) q i noise j⟩

end CIRCTSSA.Deep
