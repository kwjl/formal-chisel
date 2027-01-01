module
import BoomSoC
import PrivateBridge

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
