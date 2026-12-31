module
import BoomSoC

open BoomSoC BoomFullTrace

-- A consumer independent of the proof generator and internal lemmas.
example : Hart = Fin 64 := rfl
example : BoomFabric.ports.size = 27 := by decide
example (a b : Chip) (i : Input) (hi : i.reset = 1) (x y : Nat → Noise) (xs : List Input) :
    trace native BoomFabric.hw a x (i :: xs) =
    trace reference BoomFabric.firrtl b y (i :: xs) :=
  (qualified64 a b i hi x y xs).2.2.2.2.2.2.2

#check independent64
