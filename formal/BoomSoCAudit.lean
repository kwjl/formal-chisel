module
import BoomSoC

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
