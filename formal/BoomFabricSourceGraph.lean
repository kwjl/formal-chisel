import BoomFabric
import CIRCTWireWidth

/- Pointwise access to the shared controller. The elaborated combinational
   graph is sampled at the old register bank. A proof about one driver
   can use its predecessors directly, without replaying any other cone
   in the kernel. -/
namespace BoomFabric.SourceGraph
open CIRCTSSA FabricReset.Cert
open Private.Next (prior)
open Private.Row (before denotes)
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
abbrev Values := Array Nat

def wires (g : Raw) (d : Source) (s u : Values) :=
  (g.graph d).body.foldl (fun a o => a.push (denote (g.graph d).widths a o)) (u ++ s)

def slot (g : Raw) (d : Source) (j : Nat) := g.pins.read 17 (d.outs.size + j)

-- Save the value of a driver after its row has executed. Later rows
-- only append, so every operand can be read back from the final array.
private theorem saved (ws init : Values) (l : List Node) (o : Node) (r : List Node) :
    let f := fun (a : Values) (n : Node) => a.push (denote ws a n)
    let v := l.foldl f init
    let w := (l ++ o :: r).foldl f init
    w.extract 0 v.size = v ∧ w[v.size]! = denote ws v o := by
  intro f v w
  have stable (a : Values) (k : Nat) (h : k < a.size) (t : List Node) :
      (t.foldl f a).extract 0 k = a.extract 0 k ∧ (t.foldl f a)[k]! = a[k]! := by
    induction t generalizing a with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      rw [List.foldl_cons]
      obtain ⟨e, g⟩ := ih (f a x) (by simp [f]; omega)
      rw [e,g]
      simp [f, Nat.le_of_lt h, getElem!_def, Array.getElem?_push, Nat.ne_of_lt h]
  unfold w
  rw [List.foldl_append, List.foldl_cons]
  have h := stable (f v o) v.size (by simp [f]) r
  change (r.foldl f (f v o)).extract 0 v.size = v ∧ (r.foldl f (f v o))[v.size]! = _
  rw [h.1, h.2]
  simp [f]

variable {g : Raw} {d : Source} {s u : Values}

theorem wire_eq (hs : s.size = d.regs) (hu : u.size = d.ins.size)
    (i : Nat) (lo : d.base ≤ i) (hi : i < d.limit) :
    (wires g d s u)[i]! =
      denote (g.graph d).widths ((wires g d s u).extract 0 i) (g.node i) := by
  let k := i - d.base
  let l := (g.graph d).body
  have hk : k < l.length := by
    simp only [l, Raw.graph, List.length_ofFn, k]
    unfold Source.limit at hi
    omega
  have parts : l.take k ++ l[k] :: l.drop (k+1) = l := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have node : l[k] = g.node i := by
    simp [l, Raw.graph, k, Nat.add_sub_of_le lo]
  have len (xs : List Node) (a : Values) :
      (xs.foldl (fun v o => v.push (denote (g.graph d).widths v o)) a).size = a.size + xs.length := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  have res := saved (g.graph d).widths (u ++ s) (l.take k) l[k] (l.drop (k+1))
  dsimp only at res
  rw [parts, len, Array.size_append, hs, hu, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hk)] at res
  rw [show d.ins.size + d.regs + k = i from Nat.add_sub_of_le lo, node] at res
  unfold wires
  rw [res.1, res.2]

theorem successor (g : Raw) (d : Source) (s u : Values) (j : Nat) (hj : j < d.regs) :
    (run (g.graph d) s u).2[j]! = (wires g d s u)[slot g d j]! := by
  have bound : d.outs.size + j < (d.outs.size + d.regs) := Nat.add_lt_add_left hj _
  simp only [run, wires, slot, getElem!_def, Array.getElem?_extract,
    List.size_toArray, List.length_map, Nat.min_self, List.getElem?_toArray, List.getElem?_map,
    show (g.graph d).outputs = d.outs from rfl,
    show (g.graph d).yields = List.ofFn (n := (d.outs.size + d.regs)) (fun i => g.pins.read 17 i.val) from rfl,
    List.length_ofFn, List.getElem?_ofFn, dif_pos bound, Option.map_some]
  simp [hj]

theorem initial (hs : s.size = d.regs) (hu : u.size = d.ins.size)
    (i : Nat) (hi : i < d.base) : (wires g d s u)[i]! = (u ++ s)[i]! := by
  have keep (l : List Node) (v : Values) (h : i < v.size) :
      (l.foldl (fun a o => a.push (denote (g.graph d).widths a o)) v)[i]! = v[i]! := by
    induction l generalizing v with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih _ (by simp; omega)]
      simp [getElem!_def, Array.getElem?_push, Nat.ne_of_lt h]
  exact keep _ _ (by simpa [hu, hs, Source.base] using hi)

theorem width (g : Raw) (d : Source) (i : Nat) (hi : i < d.limit) :
    (g.graph d).widths[i]! = g.sizes.read 19 i := by
  simp [Raw.graph, getElem!_def, Array.getElem?_ofFn,hi]

structure Valid (g : Raw) (d : Source) : Prop where
  widths : g.sizes = d.table.widths
  inputs : Slice d.inputOK 0 d.base
  ops : Slice d.table.testOp d.base d.limit
  links : Slice (g.matchesAt d) d.base d.limit

theorem good : Valid raw source := ⟨rfl, ins, ops, ssa⟩

def start (g : Raw) (d : Source) (state inputs : Nat → Nat) :=
  FabricReset.pack (g.graph d).inputs inputs ++ FabricReset.pack (g.graph d).state state

theorem startBound (ok : Valid g d) (state inputs : Nat → Nat) (k : Nat) (h : k < d.base) :
    (start g d state inputs)[k]! < 2 ^ g.sizes.read 19 k := by
  have check := ok.inputs k (Nat.zero_le _) h
  unfold Source.base at h
  by_cases hk : k < d.ins.size
  · have m : d.ins[k]! = g.sizes.read 19 k := by
      simp only [Source.inputOK, Bool.and_eq_true, if_pos hk, beq_iff_eq] at check
      rw [ok.widths]
      exact check.1.2
    rw [← m]
    simp [start, FabricReset.pack, Raw.graph, getElem!_def, Array.getElem?_append, hk]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · have hreg : k - d.ins.size < d.regs := by omega
    simp [start, FabricReset.pack, Raw.graph, getElem!_def, Array.getElem?_append, hk,
      Array.getElem?_ofFn, hreg,Nat.add_sub_of_le (Nat.le_of_not_lt hk)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

def all (g : Raw) (d : Source) (state inputs : Nat → Nat) :=
  wires g d (FabricReset.pack (g.graph d).state state) (FabricReset.pack (g.graph d).inputs inputs)

theorem current (g : Raw) (d : Source) (state inputs : Nat → Nat)
    (j i w : Nat) (pos : j = d.ins.size + i) (hi : i < d.regs)
    (size : g.sizes.read 19 j = w) :
    (all g d state inputs)[j]! = state i % 2 ^ w := by
  subst j w
  unfold all
  rw [initial (by simp [Raw.graph,FabricReset.pack]) (by simp [Raw.graph,FabricReset.pack])
      _ (Nat.add_lt_add_left hi d.ins.size)]
  simp [FabricReset.pack, Raw.graph, getElem!_def, Array.getElem?_append,
    Array.getElem?_ofFn, hi]

theorem eval (g : Raw) (d : Source) (state inputs : Nat → Nat)
    (i : Nat) (lo : d.base ≤ i) (hi : i < d.limit) :
    (all g d state inputs)[i]! =
      denote (g.graph d).widths ((all g d state inputs).extract 0 i) (g.node i) :=
  wire_eq (by simp [Raw.graph,FabricReset.pack]) (by simp [Raw.graph,FabricReset.pack]) i lo hi

private theorem before_eq (width : Nat → Nat) (i j : Nat) :
    before width i j = if j < i then width j else 0 := by
  unfold before
  by_cases h : j < i
  · rw [if_pos h, Nat.ble_eq.mpr (show Nat.add j 1 ≤ i from h), cond_true]
  · rw [if_neg h, show Nat.ble (Nat.add j 1) i = false from Bool.eq_false_iff.mpr
      (fun eq => h (Nat.ble_eq.mp eq)), cond_false]

theorem bounded (ok : Valid g d) (state inputs : Nat → Nat) (i : Nat) (hi : i < d.limit) :
    (all g d state inputs)[i]! < 2 ^ g.sizes.read 19 i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases low : i < d.base
    · unfold all
      rw [initial (by simp [Raw.graph,FabricReset.pack]) (by simp [Raw.graph,FabricReset.pack]) _ low]
      exact startBound ok state inputs i low
    have ge := Nat.le_of_not_lt low
    have t := ok.ops _ ge hi
    have valid : validOp (g.sizes.read 19) i (encode (g.node i)) = true := by
      rw [Raw.matchOp (ok.links _ ge hi), ok.widths]
      simp only [Packed.testOp, Bool.and_eq_true] at t; exact t.1
    rw [eval _ _ _ _ _ ge hi]
    change _ < 2 ^ (g.node i).width
    apply denotes _ _ _ _ _ valid
    · intro k n eq pos
      by_cases earlier : k < i
      · have sz : g.sizes.read 19 k = n := by simpa [before_eq, earlier] using eq
        rw [prior _ earlier, ← sz]
        exact ih k earlier (Nat.lt_trans earlier hi)
      · simp [before_eq, earlier] at eq
        omega
    · intro k pos
      by_cases earlier : k < i
      · simpa [before_eq, earlier] using width g d k (Nat.lt_trans earlier hi)
      · simp [before_eq, earlier] at pos

end BoomFabric.SourceGraph
