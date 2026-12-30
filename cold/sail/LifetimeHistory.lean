import LifetimePorts

/-! Composition into the existing Sail execution. Distinguish decode
and register-map inputs from local, one-cycle allocation and port rules. -/
noncomputable section
namespace SailBridge.Lifetime
open Whole RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure Decode (prog : Image) (u : Stream) (c : Cursor) (t : Nat) (j : Lane) : Prop where
  pc : (dispatch u t j).pc = c.pc
  fetch : Sequence.lookup prog c.pc = some (word u t j)
  legal : Mixed.legal (word u t j)
  reg : (metadata u t j).dst = (d (word u t j)).zeroExtend 6
  int : (metadata u t j).kind = 0
  plain : (input u (born u t j)).fence j = 0
  plainI : (metadata u t j).fencei = 0
  bound : dst u t j < 100
  left : (entry u (born u t j) j).src = c.tags (a (word u t j))
  right : (entry u (born u t j) j).rhs = c.tags (b (word u t j))

def committed (u : Stream) (t : Nat) (c : Cursor) :=
  ∀ r, ¬pending u t (c.tags r)

-- Compare dispatch pin identities on live architectural retirements only.
-- Allocations on the same clock must avoid the post-packet committed map.
def alignedCode (prog : Image) (u : Stream) (t : Nat) (c : Cursor) : List (Option Lane) → Prop
  | [] => True
  | none :: rest => (∀ r, ¬reserved u t (c.tags r)) ∧ alignedCode prog u (t+1) c rest
  | some j :: rest =>
    (Whole.fire u t j → Decode prog u c t j) ∧ alignedCode prog u t (after u t c j) rest

theorem edge {prog u n t c j} (ok : Valid u n) (lt : t ≤ n)
    (yes : Whole.fire u t j) (decode : Decode prog u c t j) : Guard prog u c t j :=
  ⟨decode.pc,decode.fetch,decode.legal,decode.reg,decode.int,decode.plain,decode.plainI,
    decode.bound,noForeign ok lt yes decode.int,
    fun _ _ lo hi hit => matched ok lt yes lo hi hit decode.left decode.right⟩

-- Each step of one packet may replace a mapping. A committing slot's
-- destination cannot be pending even if another lane also wrote that rd.
theorem switch {prog u t c j} (dis : Disjoint u t)
    (before : committed u t c) (yes : Whole.fire u t j) (guard : Guard prog u c t j) :
    committed u t (move u t c j) := by
  have ready : ¬pending u t (dst u t j) :=
    finished dis (published yes).1 (.inl (published yes).2)
  intro r
  unfold move
  rw [info yes guard]
  simp only [low,Whole.transfer,remap]
  split
  · exact before r
  · unfold Operands.install
    split
    · exact ready
    · exact before r

theorem warm {u t c} (known : committed u t c) (hr : Rules u t)
    (free : ∀ r, ¬reserved u t (c.tags r)) : protect u t c ∧ committed u (t+1) c :=
  ⟨fun r => blocked hr (known r),fun r => persists (known r) (free r)⟩

theorem restore {prog u n t c xs} (rules : Valid u n)
    (inside : t + (xs.filter Option.isNone).length ≤ n) (init : committed u t c)
    (code : alignedCode prog u t c xs) : domain prog u t c xs := by
  induction xs generalizing t c with
  | nil => trivial
  | cons x rest ih =>
    cases x with
    | none =>
      simp only [List.filter_cons,Option.isNone_none,if_true,List.length_cons] at inside
      obtain ⟨safe,next⟩ := warm init (rules t (by omega)) code.1
      exact ⟨safe,ih (by omega) next code.2⟩
    | some j =>
      simp only [List.filter_cons,Option.isNone_some,Bool.false_eq_true,if_false] at inside
      have le : t ≤ n := by omega
      -- A trailing partial packet would need rules only up to its issue,
      -- since every active notification strictly precedes retirement.
      have good (yes : Whole.fire u t j) : Guard prog u c t j :=
        edge rules le yes (code.1 yes)
      refine ⟨good,ih inside ?_ code.2⟩
      unfold after
      split
      · rename_i yes
        exact switch (disjoint rules le) init yes (good yes)
      · exact init

theorem derived {prog u n pc} (rules : Valid u n)
    (code : alignedCode prog u 0 (start pc) (frames n)) :
    domain prog u 0 (start pc) (frames n) := by
  apply restore rules (by rw [ticks,Nat.zero_add]; exact Nat.le_refl _)
  · intro r
    rintro ⟨j,q,on,_⟩
    exact startEmpty u j q on
  · exact code

theorem refines {prog u n pc} (rules : Valid u n)
    (code : alignedCode prog u 0 (start pc) (frames n)) (zero : u.file 0 = 0) :
    let out := scan u 0 (start pc) (frames n)
    let s := setupState (boot u pc)
    out.cursor.n = out.events.length ∧
    out.events.map RVFI.Event.order = List.range' 0 out.events.length ∧
    ∃ last result, Sequence.run prog out.events.length s = .ok () result ∧ StateOK last result ∧
      result.mem = s.mem ∧ out.cursor.pc = last.pc ∧
      ∀ r, file u n (out.cursor.tags r) = last.reg r :=
  fromReset zero (derived rules code)

end SailBridge.Lifetime
