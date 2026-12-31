module
import BoomFullTrace

-- Check the public types independently of how the generator proved them.
-- Neither edge type permits a caller-supplied encoding or step premise.
open BoomFullTrace BoomOutputs

-- Keep a truncated inventory from satisfying the interface vacuously.
example : Index = Fin 96 := rfl
example : attachments.length = 96 := by decide
example : (attachments.map fun item => item.1.order.length).sum = 339 := by decide

example (q : RawState) (i : Stimulus) (noise : Payload) :
    projected (physicalStep native q i noise) = logicalStep native (view q) i :=
  hwImport q i noise

example (q : RawState) (i : Stimulus) (noise : Payload) :
    projected (physicalStep reference q i noise) = logicalStep reference (view q) i :=
  firrtlImport q i noise

example (q r : RawState) (u p : Valuation) (h : resetPin u = 1)
    (x y : Nat → Payload) (xs : List Stimulus) :
    pins native q x ((u, p) :: xs) = pins reference r y ((u, p) :: xs) :=
  (qualifiedSRAM q r u p h x y xs).2.2.2

#check independentSRAM
