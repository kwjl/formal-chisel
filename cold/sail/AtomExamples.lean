import AtomPair

/-! Positive and negative finite histories. Each case checks the combined
order and byte witness, including a reader on a different hart. All
examples reduce in the kernel. -/
namespace SailBridge.AtomOrder.Example
open Memory Memory.Scalar
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

-- Every accepted funct5 maps back to itself in Sail's generated
-- encoder. The operation guard excludes CAS and unrecognized encodings.
theorem codes : ∀ f : BitVec 5, (SailAtom.operation f == .AMOCAS) = false →
    LeanRV64D.Functions.encdec_amoop_forwards (SailAtom.operation f) = f := by decide

def event (h r : Nat) (k : Kind) (a : Word) (n : Size) (x d : Word) : Event :=
  ⟨h,r,0,a,n,k,x,d⟩

def accepts (es : List Event) := check (fun _ => 0) (fun _ => 0) es

-- Negative input and positive source make the signed and unsigned
-- comparisons select opposite operands. The AMO.W sits in the upper
-- half. The operand has nonzero high bits. Readers check all 8 bytes.
def trial (f : BitVec 5) (w d : Word) :=
  accepts [event 0 0 .store 0 3 0x8000000101234567 0,
           event 1 0 (.amo f) 4 2 0xffffffff00000003 0xffffffff80000001,
           event 2 0 .load 0 3 0 ((w <<< 32) ||| 0x01234567)] &&
  accepts [event 0 0 .store 0 3 0x8000000000000001 0,
           event 1 0 (.amo f) 0 3 3 0x8000000000000001,
           event 2 0 .load 0 3 0 d]

theorem operations :
    trial 0 0x80000004 0x8000000000000004 = true ∧
    trial 1 3 3 = true ∧
    trial 4 0x80000002 0x8000000000000002 = true ∧
    trial 8 0x80000003 0x8000000000000003 = true ∧
    trial 12 1 1 = true ∧
    trial 16 0x80000001 0x8000000000000001 = true ∧
    trial 20 3 3 = true ∧
    trial 24 3 3 = true ∧
    trial 28 0x80000001 0x8000000000000001 = true := by decide

-- The read result is the *old* sign-extended operand, while a
-- different hart reads zero after modular overflow. Reject a stale
-- read, a post-increment return, invalid opcode and unextended result.
def overflow (f : BitVec 5) (sz : Size) (rd seen : Word) :=
  accepts [event 0 0 .store 0 sz (-1) 0,
           event 0 1 (.amo f) 0 sz 1 rd,
           event 1 0 .load 0 sz 0 seen]

theorem wrapping :
    overflow 0 2 (-1) 0 = true ∧ overflow 0 3 (-1) 0 = true ∧
    overflow 0 3 (-1) (-1) = false ∧ overflow 0 3 0 0 = false ∧
    overflow 0 2 0xffffffff 0 = false ∧ overflow 31 3 (-1) 1 = false ∧
    overflow 0 1 (-1) 0 = false := by decide

def lr := event 0 0 .lr 0 3 0 0
def sc (status : Word) := event 0 2 .sc 0 3 7 status
def remote (a : Word) := event 1 0 (.amo 1) a 2 0 0
def read (v : Word) := event 2 0 .load 0 3 0 v

-- A remote swap of zero for zero still breaks the reservation. One
-- overlapping word suffices. The next doubleword need not interfere.
theorem collision :
    accepts [lr, remote 4, sc 0, read 7] = false ∧
    accepts [lr, remote 4, sc 1, read 0] = true ∧
    accepts [lr, remote 4, sc 1, read 7] = false ∧
    accepts [lr, remote 8, sc 0, read 7] = true := by decide

theorem consumed :
    accepts [lr, event 0 1 .sc 0 3 0 1, sc 0, read 7] = false ∧
    accepts [lr, event 0 1 .sc 0 3 0 1, sc 1, read 0] = true ∧
    accepts [lr, event 0 1 .lr 8 3 0 0, sc 0, read 7] = false ∧
    accepts [lr, event 1 0 .lr 8 3 0 0, sc 0, read 7] = true ∧
    accepts [lr, event 0 1 .lr 0 2 0 0, sc 0, read 7] = false ∧
    accepts [sc 0, read 7] = false ∧ accepts [sc 1, read 0] = true := by decide

-- A positive witness for the symbolic Pair theorem, including a
-- concurrent AMO and a subsequent observation of the successful SC.
theorem witnessed :
    ∃ a r mid, Pair (fun _ => 0) [lr, remote 8] (sc 0) a r mid := by
  have ok : accepts [lr, remote 8, sc 0, read 7] = true := collision.2.2.2
  exact atomicity ok (pre := [lr, remote 8]) (post := [read 7]) rfl rfl

end SailBridge.AtomOrder.Example
