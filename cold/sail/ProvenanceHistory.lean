import ProvenanceROB

/-! Compose free-list conservation and watched-tag protection into
Sail, with actual allocations driving each enqueued integer writer. -/
noncomputable section
namespace SailBridge.Provenance
open Whole Lifetime RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure Side (u : Stream) (t : Nat) : Prop where
  vacant : ∀ j r, fresh u t j r → ¬live u t j r
  issue : ∀ j r l, sender u t j r l → Linked u t j r l
  route : ∀ j r, external u t j r →
    live u t j r ∧ ((input u (stamp u j r t)).ops j).kind ≠ 0
  producer : ∀ w ∈ ports u t, w.1 = 1 → pending u t w.2.1
  exclusive : ∀ l, (WindowRTL.writePort (output u t) l).1 = 1 →
    Retirement.survives (WindowRTL.writePort (output u t) l).2.1 (suffix u t l)

structure OperandsOK (prog : Image) (u : Stream) (c : Cursor) (t : Nat) (j : Lane) : Prop where
  pc : (dispatch u t j).pc = c.pc
  fetch : Sequence.lookup prog c.pc = some (word u t j)
  legal : Mixed.legal (word u t j)
  reg : (metadata u t j).dst = (d (word u t j)).zeroExtend 6
  int : (metadata u t j).kind = 0
  plain : (input u (born u t j)).fence j = 0
  plainI : (metadata u t j).fencei = 0
  left : (entry u (born u t j) j).src = c.tags (a (word u t j))
  right : (entry u (born u t j) j).rhs = c.tags (b (word u t j))

structure Inputs (x : Clock) (u : Stream) (n : Nat) : Prop where
  healthy : Healthy x n
  drive : ∀ k, k < n → Driven x u k
  side : ∀ k, k < n → Side u k

def program (x : Clock) (prog : Image) (u : Stream) (t : Nat) (c : Cursor) :
    List (Option Lane) → Prop
  | [] => True
  | none :: rest =>
    (Sources u t c ∧ Returns x u t c) ∧ program x prog u (t+1) c rest
  | some j :: rest =>
    (Whole.fire u t j → OperandsOK prog u c t j) ∧ program x prog u t (after u t c j) rest

theorem recover {x u n prog t c} (h : Inputs x u n) (xs : List (Option Lane))
    (len : t + (xs.filter Option.isNone).length = n)
    (old : locked x u t) (held : heldMap x t c)
    (code : program x prog u t c xs) :
    (∀ k, t ≤ k → k < n → Lifetime.Rules u k) ∧ Lifetime.alignedCode prog u t c xs := by
  induction xs generalizing t c with
  | nil =>
    simp at len
    exact ⟨by intros; omega,trivial⟩
  | cons a xs ih =>
    cases a with
    | none =>
      simp only [List.filter_cons,Option.isNone_none,if_true,List.length_cons] at len
      have lt : t < n := by omega
      obtain ⟨alloc,release⟩ := exclusions h.healthy (Nat.le_of_lt lt) old (h.drive t lt)
      have side := h.side t lt
      have rl : Lifetime.Rules u t :=
        ⟨alloc,side.vacant,release,side.issue,side.route,side.producer,side.exclusive⟩
      obtain ⟨l,m,safe⟩ :=
        Provenance.advance h.healthy lt old held (h.drive t lt) code.1.1 code.1.2
      obtain ⟨valid,aligned⟩ := ih (t:=t+1) (by omega) l m code.2
      refine ⟨?_,safe,aligned⟩
      intro k b d
      rcases Nat.eq_or_lt_of_le b with rfl|later
      · exact rl
      · exact valid k later d
    | some j =>
      simp only [List.filter_cons,Option.isNone_some,Bool.false_eq_true,if_false] at len
      obtain ⟨valid,aligned⟩ := ih len old (publish old held) code.2
      refine ⟨valid,?_,aligned⟩
      intro yes
      have v := code.1 yes
      have earlier := (classify yes).1
      have alloc := consumed (h.drive _ (by omega : born u t j < n)) (classify yes).2.1
      exact ⟨v.pc,v.fetch,v.legal,v.reg,v.int,v.plain,v.plainI,
        (maintained h.healthy (born u t j) (by omega) _).2 alloc.2,v.left,v.right⟩

theorem derive {x u n prog pc} (h : Inputs x u n)
    (code : program x prog u 0 (start pc) (frames n)) :
    Lifetime.Valid u n ∧ Lifetime.alignedCode prog u 0 (start pc) (frames n) := by
  have held : heldMap x 0 (start pc) := by
    intro r available
    have big : 32#7 ≤ r.zeroExtend 7 := ((warmPool x _).2.mp available).1
    bv_decide
  have old : locked x u 0 := by
    rintro _ ⟨j,r,on,_⟩
    exact False.elim (startEmpty _ _ _ on)
  obtain ⟨rules,aligned⟩ := recover h (frames n) (by rw [ticks,Nat.zero_add]) old held code
  exact ⟨fun k lt => rules k (Nat.zero_le _) lt,aligned⟩

theorem refines {x prog u n pc} (h : Inputs x u n)
    (code : program x prog u 0 (start pc) (frames n)) (zero : u.file 0 = 0) :
    let out := scan u 0 (start pc) (frames n)
    let s := setupState (boot u pc)
    out.cursor.n = out.events.length ∧
    out.events.map RVFI.Event.order = List.range' 0 out.events.length ∧
    ∃ last result, Sequence.run prog out.events.length s = .ok () result ∧ StateOK last result ∧
      result.mem = s.mem ∧ out.cursor.pc = last.pc ∧
      ∀ r, file u n (out.cursor.tags r) = last.reg r :=
  Lifetime.refines (derive h code).1 (derive h code).2 zero

end SailBridge.Provenance
