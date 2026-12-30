import Std.Tactic.BVDecide

/-! A single hart's ordered, nontrapping RVFI observations.
    Natural addressing: byte zero is the byte at addr. Inactive fields
    and high data bytes are canonicalized to zero by the producer. -/
namespace RVFI

structure Event where
  order : Nat
  pc : BitVec 64
  insn : BitVec 32
  rd : BitVec 5
  value : BitVec 64
  addr : BitVec 64
  rmask : BitVec 8
  wmask : BitVec 8
  rdata : BitVec 64
  wdata : BitVec 64
  deriving DecidableEq, Repr

def extend (data : BitVec 64) (size : BitVec 2) (unsigned : Bool) : BitVec 64 :=
  if size = 0 then
    if unsigned then data &&& 0xff else (data.extractLsb' 0 8).signExtend 64
  else if size = 1 then
    if unsigned then data &&& 0xffff else (data.extractLsb' 0 16).signExtend 64
  else if size = 2 then
    if unsigned then data &&& 0xffffffff else (data.extractLsb' 0 32).signExtend 64
  else data

def Event.size (e : Event) := e.insn.extractLsb' 12 2
def Event.unsigned (e : Event) := e.insn.getLsbD 14
def Event.load (e : Event) := e.insn.extractLsb' 0 7 = 3
def Event.store (e : Event) := e.insn.extractLsb' 0 7 = 35
def bytes (size : BitVec 2) : BitVec 8 :=
  if size = 0 then 1 else if size = 1 then 3 else if size = 2 then 15 else 255

def Event.check (e : Event) (n : Nat) : Bool :=
  let size := e.size
  let mask := bytes size
  let aligned := (e.addr.extractLsb' 0 3 &&& ((1#3 <<< size) - 1)) == 0
  e.order == n && e.insn.extractLsb' 0 2 == 3 && (e.rd != 0 || e.value == 0) &&
  (if e.insn.extractLsb' 0 7 == 3 then
     aligned && e.rmask == mask && e.wmask == 0 && e.wdata == 0 &&
     e.rd == e.insn.extractLsb' 7 5 && !(size == 3 && e.unsigned) &&
     e.rdata == extend e.rdata size true &&
     (e.rd == 0 || e.value == extend e.rdata size e.unsigned)
   else if e.insn.extractLsb' 0 7 == 35 then
     aligned && !e.unsigned && e.wmask == mask && e.rmask == 0 && e.rdata == 0 &&
     e.rd == 0 && e.wdata == extend e.wdata size true
   else
     e.rmask == 0 && e.wmask == 0 && e.addr == 0 && e.rdata == 0 && e.wdata == 0)

def ordered (n : Nat) : List Event → Bool
  | [] => true
  | e :: es => e.check n && ordered (n+1) es

theorem at_order (es : List Event) (n i : Nat) (ok : ordered n es = true)
    {e : Event} (at_i : es[i]? = some e) : e.check (n+i) = true := by
  induction es generalizing i n with
  | nil => simp at at_i
  | cons x xs ih =>
    simp only [ordered, Bool.and_eq_true] at ok
    obtain ⟨first, rest⟩ := ok
    cases i with
    | zero => simp at at_i; subst x; exact first
    | succ i =>
      rw [show n+i.succ = n+1+i by omega]
      exact ih (n+1) i rest at_i

-- Any indexed retirement in a checked trace has exactly the corresponding
-- Sail observation, including the active memory bytes and the PC.
def Agreement (rtl sail : List Event) :=
  rtl = sail ∧ ordered 0 rtl = true ∧ rtl ≠ []

theorem retirement {rtl sail : List Event} (ok : Agreement rtl sail)
    (i : Nat) {e : Event} (at_i : rtl[i]? = some e) :
    sail[i]? = some e ∧ e.order = i := by
  have step := at_order rtl 0 i ok.2.1 at_i
  simp only [Event.check, Bool.and_eq_true, beq_iff_eq, Nat.zero_add] at step
  exact ⟨ok.1 ▸ at_i,step.1.1.1⟩

theorem load_result {rtl sail : List Event} (ok : Agreement rtl sail)
    (i : Nat) {e : Event} (at_i : rtl[i]? = some e) (ld : e.load) (nz : e.rd ≠ 0) :
    sail[i]? = some e ∧ e.rmask = bytes e.size ∧ e.value = extend e.rdata e.size e.unsigned := by
  have h := at_order rtl 0 i ok.2.1 at_i
  unfold Event.load at ld
  simp only [Event.check, ld, beq_self_eq_true, if_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, nz, false_or] at h
  exact ⟨(retirement ok i at_i).1,h.2.1.1.1.1.1.1.2,h.2.2⟩

end RVFI
