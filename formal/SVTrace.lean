import CIRCTComplete
import CIRCTFeedback
import SVProjection
import GraphImages
import GraphWire

/- Both traces decode complete graph images and execute structured packed
   RTL, including the two different private state layouts. Only the named
   reset pair has the cross-export statement. Each individual flat-array
   simulation also keeps every private register, with no reset hypothesis. -/
namespace CIRCTSSA.SV
open Images BoomSoC BoomFullTrace
open BoomFabric (resetIndex)
set_option maxHeartbeats 15000000
set_option maxRecDepth 48000

def load (bytes : ByteArray) := (Wire.decode bytes).map emit

theorem loaded (g : Graph) : load (Wire.serialize g) = some (emit g) := by
  simp [load, Wire.roundtrip]

def controller (m : Module) : Feedback.Shared := fun q reset u =>
  m.tick (FabricReset.pack m.state (fun j => q.getD j 0))
    (FabricReset.pack m.inputs (FabricReset.drive resetIndex reset u))

theorem controllerEq (g : Graph) : controller (emit g) = Feedback.source g := by
  funext q r u
  unfold controller
  rw [correct]
  rfl

def full (d : Private.Design) (tile fabric : ByteArray) := do
  let t ← load tile
  let p ← load fabric
  return Feedback.simulate (Feedback.tile d t.tick) (controller p)

theorem hw64 :
    full PrivateHW.tile (Wire.serialize tileHW) (Wire.serialize sharedHW) =
    some (Feedback.simulate (Feedback.tile PrivateHW.tile
      (Private.Next.edge PrivateHW.tile PrivateHW.rows)) (Feedback.replay BoomFabric.hw)) := by
  simp only [full, loaded, bind, Option.bind, correct, controllerEq,
    tileHW, hwIdentity, Feedback.hw64]
  rfl

theorem ref64 :
    full PrivateFIRRTL.tile (Wire.serialize tileRef) (Wire.serialize sharedRef) =
    some (Feedback.simulate (Feedback.tile PrivateFIRRTL.tile
      (Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows)) (Feedback.replay BoomFabric.firrtl)) := by
  simp only [full, loaded, bind, Option.bind, correct, controllerEq,
    tileRef, refIdentity, Feedback.firrtl64]
  rfl

def step (f : Circuit) (p : Feedback.Shared) (q : Chip) (i : Input) (x : Noise) :=
  finish f q i x (p q.fabric i.reset (drive i (launch f q i) q.ram))

def samples (f : Circuit) (p : Feedback.Shared) (q : Chip) (x : Nat → Noise) :
    List Input → List Sample
  | [] => []
  | i :: xs =>
    let now := step f p q i (x xs.length)
    now.1 :: samples f p now.2 x xs

theorem replay (f : Circuit) (g : Graph) (q : Chip) (x : Nat → Noise) (xs : List Input) :
    samples f (controller (emit g)) q x xs = sourceTrace f g q x xs := by
  rw [controllerEq]
  induction xs generalizing q with
  | nil => rfl
  | cons i xs ih =>
    rw [samples, sourceTrace, ih]
    rfl

abbrev Projection := Module → (Nat → Nat) → Circuit

def execute (project : Projection) (tile fabric : ByteArray) (extra : Nat → Nat)
    (q : Chip) (x : Nat → Noise) (xs : List Input) : Option (List Sample) := do
  let t ← load tile
  let p ← load fabric
  return samples (project t extra) (controller p) q x xs

theorem executeImage (project : Projection) (tile fabric : Graph) (extra : Nat → Nat)
    (q : Chip) (x : Nat → Noise) (xs : List Input) :
    execute project (Wire.serialize tile) (Wire.serialize fabric) extra q x xs =
      some (sourceTrace (project (emit tile) extra) fabric q x xs) := by
  unfold execute
  rw [loaded, ← replay]
  simp only [bind, Option.bind, loaded]
  rfl

noncomputable def native := execute PrivateHW.Pins.machine
  (Wire.serialize tileHW) (Wire.serialize sharedHW)
noncomputable def reference := execute PrivateFIRRTL.Pins.machine
  (Wire.serialize tileRef) (Wire.serialize sharedRef)

-- Exhibit a successful common result. Equality of two decode failures
-- would be insufficient, as would equality of only the final outputs.
theorem trace64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result := by
  simp only [native, reference, executeImage, tileHW, tileRef, hwIdentity, refIdentity,
    PrivateHW.Pins.machineEq, PrivateFIRRTL.Pins.machineEq]
  exact ⟨_, rfl, (congrArg some (CIRCTSSA.Deep.source64 l r a b i hi x y xs)).symm⟩

theorem qualified64 (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    BoomSoC.Wiring.certified ∧ BoomFabric.LinkedSources ∧
    PrivateHW.AllImages ∧ PrivateFIRRTL.AllImages ∧
    PrivateHW.attachedCommands ∧ PrivateFIRRTL.attachedCommands ∧
    ∃ result, native l a x (i :: xs) = some result ∧ reference r b y (i :: xs) = some result :=
  ⟨BoomSoC.Wiring.checked, BoomFabric.links, PrivateHW.allImages, PrivateFIRRTL.allImages,
    PrivateHW.commands, PrivateFIRRTL.commands, trace64 l r a b i hi x y xs⟩

end CIRCTSSA.SV
