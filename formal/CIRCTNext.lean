import CIRCTMemory

/- Extract the simultaneous register drivers and SRAM commands directly
   from the private normalized graph. A wire appearing on an RHS is read
   from the combinational evaluation of the old state. No wire or packet
   valuation is an input to the extracted circuit. -/
namespace CIRCTSSA.Private.Next
open Design FabricReset.Cert
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev Values := Array Nat

def wires (d : Design) (s u : Values) :=
  d.graph.body.foldl (fun a o => a.push (denote d.graph.widths a o)) (u ++ s)

def slot (d : Design) (j : Nat) := d.named.pin (d.outputs.size + j)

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

variable {d : Design} {s u : Values}

theorem wire_eq (hs : s.size = d.regs) (hu : u.size = d.inputs.size)
    (i : Nat) (lo : d.base ≤ i) (hi : i < d.limit) :
    (wires d s u)[i]! =
      denote d.graph.widths ((wires d s u).extract 0 i) (d.named.node i) := by
  let k := i - d.base
  let l := d.graph.body
  have hk : k < l.length := by
    simp only [l, graph, List.length_ofFn, k]
    unfold limit at hi
    omega
  have parts : l.take k ++ l[k] :: l.drop (k+1) = l := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have node : l[k] = d.named.node i := by
    simp [l, graph, k, Nat.add_sub_of_le lo]
  have len (xs : List Node) (a : Values) :
      (xs.foldl (fun v o => v.push (denote d.graph.widths v o)) a).size = a.size + xs.length := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  have res := saved d.graph.widths (u ++ s) (l.take k) l[k] (l.drop (k+1))
  dsimp only at res
  rw [parts, len, Array.size_append, hs, hu, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hk)] at res
  rw [show d.inputs.size + d.regs + k = i from Nat.add_sub_of_le lo, node] at res
  unfold wires
  rw [res.1, res.2]

theorem successor (d : Design) (s u : Values) (j : Nat) (hj : j < d.regs) :
    (run d.graph s u).2[j]! = (wires d s u)[slot d j]! := by
  have bound : d.outputs.size + j < d.total := Nat.add_lt_add_left hj _
  simp only [run, wires, slot, getElem!_def, Array.getElem?_extract,
    List.size_toArray, List.length_map, Nat.min_self, List.getElem?_toArray, List.getElem?_map,
    show d.graph.outputs = d.outputs from rfl,
    show d.graph.yields = List.ofFn (n := d.total) (fun i => d.named.pin i.val) from rfl,
    List.length_ofFn, List.getElem?_ofFn, dif_pos bound, Option.map_some]
  simp [total, hj]

theorem initial (hs : s.size = d.regs) (hu : u.size = d.inputs.size)
    (i : Nat) (hi : i < d.base) : (wires d s u)[i]! = (u ++ s)[i]! := by
  have keep (l : List Node) (v : Values) (h : i < v.size) :
      (l.foldl (fun a o => a.push (denote d.graph.widths a o)) v)[i]! = v[i]! := by
    induction l generalizing v with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih _ (by simp; omega)]
      simp [getElem!_def, Array.getElem?_push, Nat.ne_of_lt h]
  exact keep _ _ (by simpa [hu, hs, base] using hi)

-- Every sample uses just the prefix available before the consuming
-- instruction. Even a malformed forward reference cannot see the future.
def sample (v : Values) (i j : Nat) := (v.extract 0 i)[j]!

structure Write where
  width : Nat
  bits : Nat
  address : Nat
  data : Nat

def Write.apply (q : Nat) (w : Write) :=
  Memory.inject w.width w.bits q w.address w.data

structure Packet where
  clear : Bool
  writes : List Write

def Packet.apply (p : Packet) (old : Nat) :=
  p.writes.foldl Write.apply (if p.clear then 0 else old)

-- Branches are resolved before applying the commands. A nested inject
-- appends to the packet, so later writes have priority at equal addresses.
inductive Plan where
  | hold
  | clear
  | branch (i sel : Nat) (yes no : Plan)
  | write (i width bits addr data : Nat) (prev : Plan)
  | invalid

def Plan.ok : Plan → Bool
  | .hold | .clear => true
  | .branch _ _ a b => a.ok && b.ok
  | .write _ _ _ _ _ a => a.ok
  | .invalid => false

def Plan.issue (v : Values) : Plan → Packet
  | .hold => ⟨false, []⟩
  | .clear => ⟨true, []⟩
  | .branch i g a b => if sample v i g = 0 then b.issue v else a.issue v
  | .write i w bits addr data a =>
    let p := a.issue v
    ⟨p.clear, p.writes ++ [⟨w, bits, sample v i addr, sample v i data⟩]⟩
  | .invalid => ⟨false, []⟩

-- Fuel bounds extraction, never execution time. The coverage certificate
-- must check both arms of every branch for the entire tile.
def decode (d : Design) (old row : Nat) : Nat → Nat → Plan
  | 0, _ => .invalid
  | fuel+1, i =>
    if i = old then .hold else
    if d.base ≤ i ∧ i < d.limit then
      let o := d.named.node i
      match o.tag with
      | .constant => if o.a = 0 then .clear else .invalid
      | .mux =>
        if o.b < i ∧ o.c < i then
          .branch i o.a (decode d old row fuel o.b) (decode d old row fuel o.c)
        else .invalid
      | .arrayInject =>
        if o.a < i ∧ o.c < d.limit ∧ d.named.width o.c = row then
          .write i o.width row o.b o.c (decode d old row fuel o.a)
        else .invalid
      | _ => .invalid
    else .invalid

theorem prior (v : Values) {k i : Nat} (h : k < i) :
    (v.extract 0 i)[k]! = v[k]! := by
  by_cases g : k < v.size
  · simp [Nat.lt_min.mpr ⟨h, g⟩, g]
  · simp [getElem!_def, Array.getElem?_extract, g]

theorem decoded (hs : s.size = d.regs) (hu : u.size = d.inputs.size)
    (old row fuel i : Nat) (ok : (decode d old row fuel i).ok = true) :
    ((decode d old row fuel i).issue (wires d s u)).apply (wires d s u)[old]! =
      (wires d s u)[i]! := by
  induction fuel generalizing i with
  | zero => simp [decode, Plan.ok] at ok
  | succ fuel ih =>
    rw [decode] at ok ⊢
    split
    · next h => subst i; rfl
    next ne =>
      split
      next h =>
        rw [if_neg ne, if_pos h] at ok
        rw [wire_eq hs hu i h.1 h.2]
        generalize d.named.node i = o at ok ⊢
        obtain ⟨k,w,a,b,c⟩ := o
        cases k <;> simp only [Plan.ok, Bool.false_eq_true] at ok ⊢
        all_goals try contradiction
        · split at ok
          next eq =>
            subst a
            rfl
          simp [Plan.ok] at ok
        · split at ok
          next hbc =>
            simp only [Plan.ok, Bool.and_eq_true] at ok
            rw [if_pos hbc]
            simp only [Plan.issue, denote, sample, prior _ hbc.1, prior _ hbc.2]
            split
            · exact ih c ok.2
            · exact ih b ok.1
          contradiction
        · split at ok
          next hc =>
            have ww := Ports.width d c row hc.2.1 hc.2.2
            rw [if_pos hc]
            simp only [prior _ hc.1, Plan.issue, Packet.apply,
              List.foldl_append, List.foldl_cons, List.foldl_nil, Memory.inject_eq, ww]
            exact congrArg (fun old => Memory.inject w row old (sample (wires d s u) i b)
              (sample (wires d s u) i c)) (ih a ok)
          simp [Plan.ok] at ok
      next h => simp [ne, h, Plan.ok] at ok

-- Scalar updates in both exports are input bypasses, masked updates,
-- conditional moves and concatenations. Reject any other final opcode.
inductive Reg where
  | bypass (input : Nat)
  | mask (i a b : Nat)
  | select (i g t f : Nat)
  | join (i a b low : Nat)
  | invalid

def Reg.ok : Reg → Bool
  | .invalid => false
  | _ => true

def Reg.eval (v : Values) : Reg → Nat
  | .bypass i => v[i]!
  | .mask i a b => sample v i a &&& sample v i b
  | .select i g t f => if sample v i g = 0 then sample v i f else sample v i t
  | .join i a b low => (sample v i a * 2^low) ||| sample v i b
  | .invalid => 0

def driver (d : Design) (i : Nat) : Reg :=
  if i < d.inputs.size then .bypass i else
  if d.base ≤ i ∧ i < d.limit then
    let o := d.named.node i
    match o.tag with
    | .and => .mask i o.a o.b
    | .mux => .select i o.a o.b o.c
    | .concat => .join i o.a o.b o.c
    | _ => .invalid
  else .invalid

theorem scalar (hs : s.size = d.regs) (hu : u.size = d.inputs.size)
    (i : Nat) (ok : (driver d i).ok = true) :
    (driver d i).eval (wires d s u) = (wires d s u)[i]! := by
  unfold driver at *
  split
  · rfl
  next ne =>
    split
    next h =>
      rw [if_neg ne, if_pos h] at ok
      rw [wire_eq hs hu i h.1 h.2]
      generalize d.named.node i = o at ok ⊢
      obtain ⟨k,w,a,b,c⟩ := o
      cases k <;> first | rfl | contradiction
    next h => simp [ne, h, Reg.ok] at ok

-- Zero marks a scalar. A positive entry gives the SRAM row width.
-- There is no default scalar route for an unsupported memory plan.
def check (d : Design) (rows : Pages) (j : Nat) :=
  let bits := rows.read 19 j
  let i := slot d j
  bif Nat.beq bits 0 then (driver d i).ok
  else (decode d (d.inputs.size + j) bits 24 i).ok

def Checked (d : Design) (rows : Pages) := Slice (check d rows) 0 d.regs

def commit (d : Design) (rows : Pages) (v s : Values) (j : Nat) : Nat :=
  let bits := rows.read 19 j
  let i := slot d j
  bif Nat.beq bits 0 then (driver d i).eval v
  else ((decode d (d.inputs.size + j) bits 24 i).issue v).apply s[j]!

theorem commits {rows : Pages} (ok : Checked d rows)
    (hs : s.size = d.regs) (hu : u.size = d.inputs.size) (j : Nat) (hj : j < d.regs) :
    commit d rows (wires d s u) s j = (run d.graph s u).2[j]! := by
  have h := ok j (Nat.zero_le _) hj
  rw [successor _ _ _ _ hj]
  simp only [commit, check] at h ⊢
  cases k : Nat.beq (rows.read 19 j) 0 <;> simp only [k, cond_true, cond_false] at h ⊢
  · have e : (wires d s u)[d.inputs.size + j]! = s[j]! := by
      rw [initial hs hu _ (Nat.add_lt_add_left hj _)]
      simp [getElem!_def, Array.getElem?_append_right, hu]
    rw [← e]
    exact decoded hs hu _ _ _ _ h
  exact scalar hs hu _ h

def edge (d : Design) (rows : Pages) (s u : Values) :=
  let v := wires d s u
  let ports := Array.ofFn (n := d.outputs.size) fun j => v[d.named.pin j.val]!
  let next := Array.ofFn (n := d.regs) fun j => commit d rows v s j.val
  (ports, next)

theorem exact_edge {rows : Pages} (ok : Checked d rows)
    (hs : s.size = d.regs) (hu : u.size = d.inputs.size) :
    edge d rows s u = run d.graph s u := by
  apply Prod.ext
  · apply Array.ext_getElem?
    intro i
    simp only [edge, wires, run, Array.getElem?_ofFn, Array.getElem?_extract, List.size_toArray,
      List.length_map, show d.graph.outputs = d.outputs from rfl,
      show d.graph.yields = List.ofFn (n := d.total) (fun i => d.named.pin i.val) from rfl,
      List.length_ofFn, Nat.min_eq_left (show d.outputs.size ≤ d.total from Nat.le_add_right ..),
      Nat.sub_zero, Nat.zero_add, List.getElem?_toArray, List.getElem?_map, List.getElem?_ofFn]
    by_cases h : i < d.outputs.size
    · simp [h, show i < d.total from Nat.lt_of_lt_of_le h (Nat.le_add_right ..)]
    simp [h]
  · apply Array.ext
    · simp [edge, run, graph, total]
    intro j hj hr
    have lt : j < d.regs := by simpa [edge] using hj
    simp only [edge, Array.getElem_ofFn]
    exact (commits ok hs hu j lt).trans (getElem!_pos _ j hr)

theorem exact_trace {rows : Pages} (ok : Checked d rows) (cert : d.Certified)
    (s : Values) (xs : List Values) (hs : s.size = d.regs)
    (hu : ∀ u ∈ xs, u.size = d.inputs.size) :
    trace (edge d rows) s xs = trace (RTLReplay.step d.program) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih =>
    have h := (exact_edge ok hs (hu u (by simp))).trans (cert.2.2.1 _ _)
    rw [trace, trace, ← h, ih _ (by simp [edge]) (fun i hi => hu i (List.mem_cons_of_mem _ hi))]

end CIRCTSSA.Private.Next
