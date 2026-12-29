import Bridge

noncomputable section
namespace SailBridge
open RVFI LeanRV64D.Functions

local instance (e : Event) : Decidable e.load := by unfold Event.load; infer_instance
local instance (e : Event) : Decidable e.store := by unfold Event.store; infer_instance

-- Only x0 is known at reset. Record the last observed architectural write
-- to each register. A missing base cannot be filled in by a zero default.
abbrev File := BitVec 5 → Option (BitVec 64)
def initial : File := fun k => if k = 0 then some 0 else none

def update (f : File) (e : Event) : File :=
  fun k => if k ≠ 0 ∧ e.rd = k then some e.value else f k

def offset (e : Event) : BitVec 64 :=
  sign_extend (if e.load then immediate e else storeImm e)

def effective (f : File) (e : Event) :=
  (f (e.insn.extractLsb' 15 5)).map (· + offset e)

def addresses (f : File) : List Event → Bool
  | [] => true
  | e :: es =>
    (if e.load ∨ e.store then effective f e == some e.addr else true) &&
    addresses (update f e) es

-- Every address follows from earlier writes, using the generated Sail
-- sign extension of the encoded I or S immediate, modulo XLEN.
theorem address_at (es : List Event) (f : File) (ok : addresses f es = true)
    (i : Nat) {e : Event} (at_i : es[i]? = some e) (mem : e.load ∨ e.store) :
    effective ((es.take i).foldl update f) e = some e.addr := by
  induction es generalizing f i with
  | nil => simp at at_i
  | cons x xs ih =>
    simp only [addresses, Bool.and_eq_true] at ok
    cases i with
    | zero =>
      simp at at_i
      subst x
      simpa only [List.take_zero, List.foldl_nil, if_pos mem, beq_iff_eq] using ok.1
    | succ i =>
      simpa only [List.take_succ_cons, List.foldl_cons] using ih _ ok.2 i at_i

end SailBridge

#print axioms SailBridge.address_at
