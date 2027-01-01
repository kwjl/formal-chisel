import CIRCTPrivate

/- Compare the original transition, the independently exported interpreter
   program and the live projection over any finite sequence of input words.
   Dead registers may disagree at power-up and after every clock. -/
namespace CIRCTSSA.Private
open RTLReplay

abbrev Circuit := Array Nat → Array Nat → Array Nat × Array Nat

def trace (edge : Circuit) (s : Array Nat) : List (Array Nat) → List (Array Nat)
  | [] => []
  | u :: us => (edge s u).1 :: trace edge (edge s u).2 us

namespace Design

def Related (d : Design) (s t : Array Nat) :=
  s.size = d.regs ∧ t.size = d.regs ∧
  ∀ j, d.keep (d.inputs.size + j) = true → s[j]! = t[j]!

def project (d : Design) := d.graph.slice d.keep

theorem edge {d : Design} (ok : d.Checked) {s t u : Array Nat}
    (rel : d.Related s t) (hu : u.size = d.inputs.size) :
    (run d.graph s u).1 = (run d.project t u).1 ∧
    d.Related (run d.graph s u).2 (run d.project t u).2 := by
  have a := agreeAppend d.keep s t u (by rw [hu]; exact rel.2.2)
  have e := extractLive d.graph d.keep (closed ok) (visible ok) s u t u
    (by simpa [graph] using rel.1) hu (by simpa [graph] using rel.2.1) hu a
  refine ⟨e.1, ?_, ?_, e.2⟩ <;> simp [run, project, Graph.slice, graph, total]

theorem sliced {d : Design} (ok : d.Checked) (s t : Array Nat) (xs : List (Array Nat))
    (rel : d.Related s t) (inputs : ∀ u ∈ xs, u.size = d.inputs.size) :
    trace (run d.graph) s xs = trace (run d.project) t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨out, next⟩ := edge ok rel (inputs u (by simp))
    rw [trace, trace]
    rw [out, ih _ _ next (fun i h => inputs i (List.mem_cons_of_mem _ h))]

def Certified (d : Design) : Prop :=
  d.Checked ∧ lower d.graph = d.program ∧
  (∀ s u, run d.graph s u = step d.program s u) ∧
  ∀ (s t : Array Nat) (xs : List (Array Nat)), d.Related s t →
    (∀ u ∈ xs, u.size = d.inputs.size) →
    trace (step d.program) s xs = trace (run d.project) t xs

theorem certify {d : Design} (ok : d.Checked) : d.Certified := by
  refine ⟨ok, lowered ok, linked ok, ?_⟩
  rw [← show run d.graph = step d.program from funext fun s => funext (linked ok s)]
  exact sliced ok

end Design
end CIRCTSSA.Private
