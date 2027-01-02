module
import BoomSoC
import PrivateBridge
import CIRCTFeedback
import CIRCTStore
import CIRCTOutbound
import CIRCTComplete
import SVTrace
import BoomOriginal
import BoomSourceStep
import BoomNative
import BoomVerified

open BoomSoC BoomFullTrace

-- A consumer independent of the proof generator and internal lemmas.
example : Hart = Fin 64 := rfl
example : BoomFabric.ports.size = 27 := by decide
example : BoomFabric.LinkedSources := BoomFabric.links
example : Wiring.certified := Wiring.checked
example : CIRCTSSA.Realizes BoomFabric.program := CIRCTSSA.correct _
example (a b : Chip) (i : Input) (hi : i.reset = 1) (x y : Nat → Noise) (xs : List Input) :
    trace native BoomFabric.hw a x (i :: xs) =
    trace reference BoomFabric.firrtl b y (i :: xs) :=
  (qualified64 a b i hi x y xs).2.2.2.2.2.2.2.2.2.2

#check independent64

example (a b : Chip) (i : Input) (hi : i.reset = 1) (x y : Nat → Noise) (xs : List Input) :
    sourceTrace native (BoomFabric.raw.graph BoomFabric.source) a x (i :: xs) =
    sourceTrace reference (BoomFabric.rawRef.graph BoomFabric.reference) b y (i :: xs) :=
  sourceIndependent64 a b i hi x y xs

open CIRCTSSA.Private.Ports

-- Pin the expected sizes even if both exports were truncated in the same way.
example : PrivateHW.tile.count = 299289 ∧ PrivateHW.tile.regs = 55516 ∧
    PrivateFIRRTL.tile.count = 279188 ∧ PrivateFIRRTL.tile.regs = 35043 ∧
    PrivateHW.tile.inputs.size = 29 ∧ PrivateHW.tile.inputs = PrivateFIRRTL.tile.inputs ∧
    PrivateHW.tile.outputs.size = 58 ∧ PrivateHW.tile.outputs = PrivateFIRRTL.tile.outputs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : PrivateHW.tile.Certified := PrivateHW.certified
example : PrivateFIRRTL.tile.Certified := PrivateFIRRTL.certified
example (f : Nat → Nat) : observed PrivateHW.tile f = PrivateHW.symbolic f := PrivateHW.outputs f
example (f : Nat → Nat) : observed PrivateFIRRTL.tile f = PrivateFIRRTL.symbolic f := PrivateFIRRTL.outputs f
example (p l r : Nat → Nat) :
    observed PrivateHW.tile (PrivatePair.hw p l) =
    observed PrivateFIRRTL.tile (PrivatePair.firrtl p r) := PrivatePair.agree p l r

-- The output function of every tile now executes the private SSA.
-- The banked symbolic transition still supplies register and SRAM updates.
example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    sourceTrace (PrivateBridge.left l) (BoomFabric.raw.graph BoomFabric.source) a x (i :: xs) =
    sourceTrace (PrivateBridge.right r) (BoomFabric.rawRef.graph BoomFabric.reference) b y (i :: xs) :=
  PrivateBridge.trace64 l r a b i hi x y xs

-- Spell out the replay and sliced implementations in the consumer. A
-- substitution of the old symbolic observer would change the statement.
open PrivateBridge (pack arguments)

private def evaluate (d : CIRCTSSA.Private.Design) (slice : Bool) (f : Nat → Nat) :=
  let eval := if slice then CIRCTSSA.run (d.graph.slice d.keep) else RTLReplay.step d.program
  pack (eval (regs d f) (CIRCTSSA.Private.Ports.pins d f)).1.toList

example (p q : Bool) (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    trace (step (fun s u => evaluate PrivateHW.tile p (PrivatePair.hw (arguments s u) l))
      updateHW supplyHW advanceHW feedHW) BoomFabric.hw a x (i :: xs) =
    trace (step (fun s u => evaluate PrivateFIRRTL.tile q (PrivatePair.firrtl (arguments s u) r))
      updateRef supplyRef advanceRef feedRef) BoomFabric.firrtl b y (i :: xs) :=
  PrivateBridge.lowered64 p q l r a b i hi x y xs

-- Both raw transitions update *all* current slots without caller-supplied
-- wires, commands, next states or symbolic bank equations.
open CIRCTSSA.Private.Next in
example (s u : Array Nat) (hs : s.size = 55516) (hu : u.size = 29) :
    edge PrivateHW.tile PrivateHW.rows s u = CIRCTSSA.run PrivateHW.tile.graph s u :=
  PrivateHW.nextState s u hs hu

open CIRCTSSA.Private.Next in
example (s u : Array Nat) (hs : s.size = 35043) (hu : u.size = 29) :
    edge PrivateFIRRTL.tile PrivateFIRRTL.rows s u = CIRCTSSA.run PrivateFIRRTL.tile.graph s u :=
  PrivateFIRRTL.nextState s u hs hu

example (f : BoomFullTrace.Circuit) (q : RawState) (i : Stimulus) (noise : Payload) (j : Index) :
    let spec := slots.get j
    let old := (spec.1.pack (BoomSRAM.image (q.2 j))).toNat
    (CIRCTSSA.Memory.packet spec.1 old (decide (resetPin i.1 = 1))
      (spec.2 (fire f q i).2)).apply old =
      (spec.1.pack (BoomSRAM.image ((physicalStep f q i noise).2.2 j))).toNat :=
  CIRCTSSA.Memory.physicalPacket f q i noise j

namespace FeedbackAudit
open CIRCTSSA.Feedback CIRCTSSA.Private.Next

example : Stable (tile PrivateHW.tile (edge PrivateHW.tile PrivateHW.rows)) := stableHW
example : Stable (tile PrivateFIRRTL.tile (edge PrivateFIRRTL.tile PrivateFIRRTL.rows)) := stableRef

example (s : System) (noise : Nat → BoomSRAM.Words) (xs : List Input) :
    simulate (tile PrivateHW.tile (edge PrivateHW.tile PrivateHW.rows))
        (replay BoomFabric.hw) s noise xs =
    simulate (tile PrivateHW.tile (CIRCTSSA.run PrivateHW.tile.graph))
        (source (BoomFabric.raw.graph BoomFabric.source)) s noise xs := by rw [hw64]

example (s : System) (noise : Nat → BoomSRAM.Words) (xs : List Input) :
    simulate (tile PrivateFIRRTL.tile (edge PrivateFIRRTL.tile PrivateFIRRTL.rows))
        (replay BoomFabric.firrtl) s noise xs =
    simulate (tile PrivateFIRRTL.tile (CIRCTSSA.run PrivateFIRRTL.tile.graph))
        (source (BoomFabric.rawRef.graph BoomFabric.reference)) s noise xs := by rw [firrtl64]

end FeedbackAudit

example (l r : Nat → Nat) : PrivateHW.updated l = PrivateFIRRTL.updated r :=
  CIRCTSSA.Immediate.agreement l r

example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    trace (step (PrivateBridge.graphHW l) (PrivateHW.updated l) supplyHW advanceHW feedHW)
      BoomFabric.hw a x (i :: xs) =
    trace (step (PrivateBridge.graphRef r) (PrivateFIRRTL.updated r) supplyRef advanceRef feedRef)
      BoomFabric.firrtl b y (i :: xs) :=
  CIRCTSSA.Immediate.independent64 l r a b i hi x y xs

example (extra : Nat → Nat) (q : RawState) (i : Stimulus) (noise : Payload) :
    let spec := slots.get 2
    let values := PrivateHW.populate extra q
    let f := PrivateHW.coordinates values (materialize q.1 (visible q.2)).1 i.1
    (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows (regs PrivateHW.tile f)
      (CIRCTSSA.Private.Ports.pins PrivateHW.tile f)).2[11]! =
      (spec.1.pack (BoomSRAM.image
        ((physicalStep (CIRCTSSA.Immediate.native values) q i noise).2.2 2))).toNat :=
  PrivateHW.physicalQueue2 extra q i noise

example (extra : Nat → Nat) (q : RawState) (i : Stimulus) (noise : Payload) :
    let spec := slots.get 2
    let values := PrivateFIRRTL.populate extra q
    let f := PrivateFIRRTL.coordinates values (materialize q.1 (visible q.2)).1 i.1
    (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows (regs PrivateFIRRTL.tile f)
      (CIRCTSSA.Private.Ports.pins PrivateFIRRTL.tile f)).2[11]! =
      (spec.1.pack (BoomSRAM.image
        ((physicalStep (CIRCTSSA.Immediate.reference values) q i noise).2.2 2))).toNat :=
  PrivateFIRRTL.physicalQueue2 extra q i noise


-- Every physical command and projected successor is part of the same
-- qualification as the paired 64-hart controller graph traces.
open CIRCTSSA in
example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    PrivateHW.AllImages ∧ PrivateFIRRTL.AllImages ∧
    PrivateHW.attachedCommands ∧ PrivateFIRRTL.attachedCommands ∧
    sourceTrace (Deep.native l) (BoomFabric.raw.graph BoomFabric.source) a x (i :: xs) =
      sourceTrace (Deep.reference r) (BoomFabric.rawRef.graph BoomFabric.reference) b y (i :: xs) :=
  Deep.qualified64 l r a b i hi x y xs

-- Pin both input byte streams and both projections in the statement. An
-- empty decoder result or accidental comparison of the same side fails.
open CIRCTSSA in
example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result,
      SV.execute PrivateHW.Pins.machine (Wire.serialize PrivateHW.tile.graph)
        (Wire.serialize (BoomFabric.raw.graph BoomFabric.source)) l a x (i :: xs) = some result ∧
      SV.execute PrivateFIRRTL.Pins.machine (Wire.serialize PrivateFIRRTL.tile.graph)
        (Wire.serialize (BoomFabric.rawRef.graph BoomFabric.reference)) r b y (i :: xs) = some result :=
  (SV.qualified64 l r a b i hi x y xs).2.2.2.2.2.2

-- Exercise both original source records and different physical ABIs.
open CIRCTSSA Shell Original in
example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result,
      Original.execute true Channels.rawHW Status.rawHW Source.rawHW Original.hwTile PrivateHW.tile.graph
        (BoomFabric.raw.graph BoomFabric.source) l a x (i :: xs) = some result ∧
      Original.execute false Channels.rawRef Status.rawRef Source.rawRef Original.refTile PrivateFIRRTL.tile.graph
        (BoomFabric.rawRef.graph BoomFabric.reference) r b y (i :: xs) = some result :=
  (Original.qualified64 l r a b i hi x y xs).2.2.2.2.2.2.2.2.2


-- Run the new projection and the source-driven response merger together.
-- The current FIFO packet and all ROB valid words must be used by the
-- next call to the tile, not merely verified as detached expressions.
open CIRCTSSA Shell in
example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result,
      SourceStep.execute true SourceStep.left SourceStep.hwTile
        (Wire.serialize PrivateHW.tile.graph) l a x (i :: xs) = some result ∧
      SourceStep.execute false SourceStep.right SourceStep.refTile
        (Wire.serialize PrivateFIRRTL.tile.graph) r b y (i :: xs) = some result :=
  (SourceStep.qualified64 l r a b i hi x y xs).2.2.2.2.2.2.2.2.2.2.2

-- A successful trace is required from both source-aware machines.
-- A syntax or byte check failure must not yield a vacuous equality.
open CIRCTSSA Shell in
example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result,
      Native.execute true Native.left Native.hwTile (Wire.serialize PrivateHW.tile.graph)
        l a x (i :: xs) = some result ∧
      Native.execute false Native.right Native.refTile (Wire.serialize PrivateFIRRTL.tile.graph)
        r b y (i :: xs) = some result :=
  (Native.qualified64 l r a b i hi x y xs).2.2.2.2.2.2.2.2.2.2.2.2.2.2


-- Require both composed machines to succeed, including both source
-- controller layouts and the full-width pre-projection RAM commands.
open CIRCTSSA Shell in
example (l r : Nat → Nat) (a b : Chip) (i : Input) (hi : i.reset = 1)
    (x y : Nat → Noise) (xs : List Input) :
    ∃ result, Verified.native l a x (i :: xs) = some result ∧
      Verified.reference r b y (i :: xs) = some result :=
  (Verified.qualified64 l r a b i hi x y xs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
