import CIRCTSSA
import FabricReset

/- Bind a separately emitted normalized CIRCT SSA graph to the replay
   stream. Keep source operand order, including unsigned and signed
   greater-than predicates. Compare every operation, yield and width. -/
namespace CIRCTSSA
open RTLReplay FabricReset.Cert

structure Raw where
  rows : Pages
  sizes : Pages
  constants : Pages
  pins : Pages

def Raw.node (g : Raw) (i : Nat) : Node :=
  let r := g.rows.read 56 i
  let tag := Nat.shiftRight r 51
  let name := match tag with
    | 24 => Kind.ugt | 25 => Kind.uge | 26 => Kind.sgt | 27 => Kind.sge
    | 31 => Kind.constant
    | n => kind n
  let ref := Nat.land (Nat.shiftRight r 34) 131071
  ⟨name, g.sizes.read 19 i, if tag == 31 then g.constants.get i else ref,
    Nat.land (Nat.shiftRight r 17) 131071, Nat.land r 131071⟩

def Raw.graph (g : Raw) (s : Source) : Graph :=
  ⟨s.ins, s.outs, Array.ofFn (n := s.regs) fun i => g.sizes.read 19 (s.ins.size + i.val),
    List.ofFn (n := s.count) fun i => g.node (s.base + i.val),
    List.ofFn (n := s.outs.size + s.regs) fun i => g.pins.read 17 i.val,
    Array.ofFn (n := s.limit) fun i => g.sizes.read 19 i.val⟩

def Raw.matchesAt (g : Raw) (s : Source) (i : Nat) :=
  let a := encode (g.node i)
  let b := s.table.op i
  a.kind == b.kind && a.a == b.a && a.b == b.b && a.c == b.c && a.width == b.width

theorem Raw.matchOp {g : Raw} {s : Source} {i : Nat} (h : g.matchesAt s i = true) :
    encode (g.node i) = s.table.op i := by
  simp only [matchesAt, Bool.and_eq_true, beq_iff_eq] at h
  generalize encode (g.node i) = a, s.table.op i = b at *
  cases a
  cases b
  simp_all

theorem Raw.translated {g : Raw} {s : Source}
    (hs : g.sizes = s.table.widths) (hy : g.pins = s.table.outputs)
    (ok : Slice (g.matchesAt s) s.base s.limit) :
    lower (g.graph s) = s.replay := by
  have hop : (fun i : Fin s.count => encode (g.node (s.base + i.val))) =
      (fun i => s.table.op (s.base + i.val)) := by
    funext i
    exact matchOp (ok _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _))
  simp [lower, graph, Source.replay, Source.result, Packed.width, hs, hy,
    List.map_ofFn, Function.comp_def, hop]

def Linked (g : Raw) (s : Source) (p : Program) :=
  lower (g.graph s) = p ∧ ∀ q u, run (g.graph s) q u = step p q u

theorem linked {g : Raw} {s : Source} (h : lower (g.graph s) = s.replay) :
    Linked g s s.replay := by
  refine ⟨h, fun q u => ?_⟩
  rw [← h, compile]

end CIRCTSSA
