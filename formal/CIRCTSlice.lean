import CIRCTSSA

/- Extract the union of the cones of the yielded wires. The caller supplies
   a conservative keep mask. Check closure under value operands, excluding
   literals, bit positions and widths. Each check reads the mask for its
   own wire and up to three operands. -/
namespace CIRCTSSA

def ClosedAt (keep : Nat → Bool) (i : Nat) (o : Node) : Bool :=
  bif keep i then
    match o.tag with
    | .constant | .invalid _ => true
    | .extract | .replicate | .parity | .bitcast => keep o.a
    | .mux | .arrayInject => keep o.a && keep o.b && keep o.c
    | _ => keep o.a && keep o.b
  else true

-- Zero dead rows in place to preserve wire numbers and result widths.
def sliceBody (keep : Nat → Bool) (base : Nat) (ops : List Node) : List Node :=
  ops.mapIdx fun j o => bif keep (base + j) then o else ⟨.constant, o.width, 0, 0, 0⟩

def Graph.slice (g : Graph) (keep : Nat → Bool) : Graph :=
  { g with body := sliceBody keep (g.inputs.size + g.state.size) g.body }

private theorem denote_agree (ws v w : Array Nat) (keep : Nat → Bool)
    (agree : ∀ i, keep i = true → v[i]! = w[i]!)
    (i : Nat) (o : Node) (live : keep i = true) (ok : ClosedAt keep i o = true) :
    denote ws v o = denote ws w o := by
  obtain ⟨k, width, a, b, c⟩ := o
  cases k <;> simp only [ClosedAt, live, cond_true, Bool.and_eq_true, denote] at ok ⊢
  all_goals
    first
    | rw [agree a ok]
    | rw [agree a ok.1, agree b ok.2]
    | rw [agree a ok.1.1, agree b ok.1.2, agree c ok.2]

-- A push affects only the new wire, even with the evaluator's total
-- indexing. No assumption on the ordering of operand references is needed.
private theorem fold_agree (ws : Array Nat) (keep : Nat → Bool) (ops : List Node)
    (base : Nat) (ok : ∀ i : Fin ops.length, ClosedAt keep (base + i.val) ops[i] = true)
    (v w : Array Nat) (hv : v.size = base) (hw : w.size = base)
    (agree : ∀ i, keep i = true → v[i]! = w[i]!) :
    ∀ i, keep i = true →
      (ops.foldl (fun a o => a.push (denote ws a o)) v)[i]! =
      ((sliceBody keep base ops).foldl (fun a o => a.push (denote ws a o)) w)[i]! := by
  induction ops generalizing base v w with
  | nil => exact agree
  | cons o os ih =>
    have head : ClosedAt keep base o = true := ok ⟨0, Nat.zero_lt_succ _⟩
    have tail (i : Fin os.length) : ClosedAt keep (base + 1 + i.val) os[i] = true := by
      simpa only [Nat.add_assoc, Nat.add_comm 1, Fin.val_succ, Fin.getElem_fin,
        List.getElem_cons_succ] using ok i.succ
    have step : sliceBody keep base (o :: os) =
        (bif keep base then o else ⟨.constant, o.width, 0, 0, 0⟩) ::
        sliceBody keep (base + 1) os := by
      simp [sliceBody, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]
    rw [step, List.foldl_cons, List.foldl_cons]
    apply ih (base + 1) tail _ _ (by simp [hv]) (by simp [hw])
    intro i hi
    by_cases h : i = base
    · subst i
      simp only [hi, cond_true, getElem!_def, Array.getElem?_push, hv, hw, ↓reduceIte,
        denote_agree ws v w keep agree base o hi head]
    · simpa only [getElem!_def, Array.getElem?_push, hv, hw, if_neg h] using agree i hi

theorem agreeAppend (keep : Nat → Bool) (s t u : Array Nat)
    (eq : ∀ j, keep (u.size + j) = true → s[j]! = t[j]!) :
    ∀ i, keep i = true → (u ++ s)[i]! = (u ++ t)[i]! := by
  intro i hi
  by_cases h : i < u.size
  · simp only [getElem!_def, Array.getElem?_append_left h]
  · have le := Nat.le_of_not_lt h
    simpa only [getElem!_def, Array.getElem?_append_right le] using
      eq (i - u.size) (by rwa [Nat.add_sub_of_le le])

-- Every output is observed. Of the remaining yields, only the next
-- values of registers in the mask are needed for the following cycle.
private theorem yields_agree (keep : Nat → Bool) (ys : List Nat) (nin nout : Nat)
    (pins : ∀ i : Fin ys.length,
      (i.val < nout ∨ keep (nin + (i.val - nout)) = true) → keep ys[i] = true)
    (v w : Array Nat) (agree : ∀ i, keep i = true → v[i]! = w[i]!) :
    let a := (ys.map (fun i => v[i]!)).toArray
    let b := (ys.map (fun i => w[i]!)).toArray
    a.extract 0 nout = b.extract 0 nout ∧
      ∀ j, keep (nin + j) = true →
        (a.extract nout a.size)[j]! = (b.extract nout b.size)[j]! := by
  dsimp only
  constructor
  · apply Array.ext (by simp)
    intro i hi _
    simp only [Array.size_extract, List.size_toArray, List.length_map, Nat.sub_zero] at hi
    simp only [Array.getElem_extract, Nat.zero_add, List.getElem_toArray, List.getElem_map]
    exact agree _ (pins ⟨i, Nat.lt_of_lt_of_le hi (Nat.min_le_right ..)⟩
      (.inl (Nat.lt_of_lt_of_le hi (Nat.min_le_left ..))))
  · intro j hj
    simp only [getElem!_def, Array.getElem?_extract, List.size_toArray, List.length_map,
      List.getElem?_toArray, List.getElem?_map, Nat.min_self]
    by_cases h : j < ys.length - nout
    · have bound := Nat.add_lt_of_lt_sub' h
      have live := pins ⟨nout + j, bound⟩ (.inr (by simpa using hj))
      simpa only [if_pos h, getElem?_pos ys (nout + j) bound, Option.map_some, getElem!_def] using
        agree (ys[nout + j]) live
    · simp only [if_neg h]

theorem extractLive (g : Graph) (keep : Nat → Bool)
    (body : ∀ i : Fin g.body.length,
      ClosedAt keep (g.inputs.size + g.state.size + i.val) g.body[i] = true)
    (pins : ∀ i : Fin g.yields.length,
      (i.val < g.outputs.size ∨ keep (g.inputs.size + (i.val - g.outputs.size)) = true) →
        keep g.yields[i] = true)
    (s u t v : Array Nat) (hs : s.size = g.state.size) (hu : u.size = g.inputs.size)
    (ht : t.size = g.state.size) (hv : v.size = g.inputs.size)
    (agree : ∀ i, keep i = true → (u ++ s)[i]! = (v ++ t)[i]!) :
    (run g s u).1 = (run (g.slice keep) t v).1 ∧
    ∀ j, keep (g.inputs.size + j) = true →
      (run g s u).2[j]! = (run (g.slice keep) t v).2[j]! :=
  yields_agree keep g.yields g.inputs.size g.outputs.size pins _ _
    (fold_agree g.widths keep g.body _ body (u ++ s) (v ++ t)
      (by simp [hs, hu]) (by simp [ht, hv]) agree)

theorem extractOfAgree (g : Graph) (keep : Nat → Bool)
    (body : ∀ i : Fin g.body.length,
      ClosedAt keep (g.inputs.size + g.state.size + i.val) g.body[i] = true)
    (pins : ∀ i ∈ g.yields, keep i = true)
    (s u t v : Array Nat) (hs : s.size = g.state.size) (hu : u.size = g.inputs.size)
    (ht : t.size = g.state.size) (hv : v.size = g.inputs.size)
    (agree : ∀ i, keep i = true → (u ++ s)[i]! = (v ++ t)[i]!) :
    run g s u = run (g.slice keep) t v := by
  have wires := fold_agree g.widths keep g.body _ body (u ++ s) (v ++ t)
    (by simp [hs, hu]) (by simp [ht, hv]) agree
  have ys := List.map_congr_left (fun i hi => wires i (pins i hi))
  simp only [run, Graph.slice, ys]

theorem extract (g : Graph) (keep : Nat → Bool)
    (body : ∀ i : Fin g.body.length,
      ClosedAt keep (g.inputs.size + g.state.size + i.val) g.body[i] = true)
    (pins : ∀ i ∈ g.yields, keep i = true)
    (s u : Array Nat) (hs : s.size = g.state.size) (hu : u.size = g.inputs.size) :
    run g s u = run (g.slice keep) s u :=
  extractOfAgree g keep body pins s u s u hs hu hs hu (fun _ _ => rfl)

theorem slice_independent (g : Graph) (keep : Nat → Bool)
    (body : ∀ i : Fin g.body.length,
      ClosedAt keep (g.inputs.size + g.state.size + i.val) g.body[i] = true)
    (pins : ∀ i ∈ g.yields, keep i = true)
    (s u t v : Array Nat) (hs : s.size = g.state.size) (hu : u.size = g.inputs.size)
    (ht : t.size = g.state.size) (hv : v.size = g.inputs.size)
    (agree : ∀ i, keep i = true → (u ++ s)[i]! = (v ++ t)[i]!) :
    run (g.slice keep) s u = run (g.slice keep) t v :=
  (extract g keep body pins s u hs hu).symm.trans
    (extractOfAgree g keep body pins s u t v hs hu ht hv agree)

end CIRCTSSA
