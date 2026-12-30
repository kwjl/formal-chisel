import AtomicWriteViews
import ReservationRun
import Data

/-! AMO write values in the mixed design. The BOOM view is the
existing private-cache store cone, including mask formation. -/
noncomputable section
namespace SailBridge.AtomicWrite
open AtomStage AtomSchedule
open NativeSystem.Data (byteMask storeHW)
open AtomicWriteViews
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000

abbrev Cmd := BitVec 5
abbrev Word := BitVec 64
abbrev Addr := BitVec 40
abbrev Size := BitVec 2

abbrev rmw (c : Cmd) := c = 4 ∨ (8 ≤ c ∧ c ≤ 15)
def wide (s : Size) := s = 2 ∨ s = 3
def aligned (a : Addr) (s : Size) := Sequence.aligned (a.zeroExtend 64) s = true

def shift (a : Addr) := a.extractLsb' 0 3 ++ 0#3
def mask (a : Addr) (s : Size) : BitVec 8 :=
  (if s = 2 then 15#8 else 255#8) <<< (a.extractLsb' 0 3)

def merge (a : Addr) (s : Size) (old value : Word) :=
  (old &&& ~~~byteMask a s) ||| ((value <<< shift a) &&& byteMask a s)

-- All commands other than ADD, logicals and comparisons select the
-- incoming data. The proofs use this default only for SWAP, SC or store.
def op {w : Nat} (c : Cmd) (o v : BitVec w) : BitVec w :=
  if c = 8 then v + o else
  if c = 9 then v ^^^ o else
  if c = 10 then v ||| o else
  if c = 11 then v &&& o else
  if c = 12 then (if v.slt o then v else o) else
  if c = 13 then (if o.slt v then v else o) else
  if c = 14 then (if v.ult o then v else o) else
  if c = 15 then (if o.ult v then v else o) else v

def result (s : Size) (c : Cmd) (o v : Word) :=
  if s == 2 then (op c (o.extractLsb' 0 32) (v.extractLsb' 0 32)).zeroExtend 64
  else op c o v

theorem commands : ∀ c, rmw c ↔
    c = 4 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by
  unfold rmw
  decide

theorem matching {c f} (cmd : kind c = .amo f) : rmw c ∧ c ≠ 1 ∧ c ≠ 7 := by
  have range : ∀ x : Cmd, (match kind x with | .amo _ => decide (rmw x) | _ => true) = true := by
    unfold rmw
    decide
  have h := range c
  simp only [cmd,decide_eq_true_eq] at h
  unfold rmw at *
  bv_decide

theorem sail {c f} (cmd : kind c = .amo f) (s : Size) (o v : Word) :
    result s c o v = SailAtom.amo f s o v := by
  have h := (matching cmd).1
  rcases (commands c).mp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [kind] at cmd <;> subst f <;>
    simp [result,op,SailAtom.amo,SailAtom.operation,SailAtom.result,SailAtom.modify,
      BitVec.slt_iff_toInt_lt,BitVec.ult_iff_toNat_lt,gt_iff_lt] <;> rfl

theorem same (a : Addr) (s : Size) (c : Cmd) (o : BitVec 128) (v : Word)
    (size : wide s) (align : aligned a s) :
    storeHW a s c o v = rocket (mask a s) c (o.extractLsb' 0 64) v := by
  simp only [storeHW,rocket,mask,wide,aligned,Sequence.aligned] at *
  bv_decide

theorem active (a : Addr) (s : Size) (c : Cmd) (o v : Word)
    (size : wide s) (align : aligned a s) :
    rocket (mask a s) c o v =
      merge a s o (result s c (o >>> shift a) (v >>> shift a)) := by
  simp only [rocket,mask,wide,aligned,Sequence.aligned,merge,byteMask,result,op,shift,Word,Size,Cmd] at *
  bv_decide

theorem oldData (b : Bool) (q : AtomCounter.State) (p : Input) (align : aligned p.addr p.size)
    (cmd : p.cmd ≠ 7) :
    (stage b q p).data = ReservationNet.word p := by
  cases b
  · simp only [stage,if_false,Bool.false_eq_true,AtomStageViews.rocket,ReservationNet.word,
      RVFI.extend,aligned,Sequence.aligned] at *
    bv_decide
  exact ReservationNet.extract p q align cmd

def positioned (a : Addr) (s : Size) (packet operand : Word) :=
  (packet &&& byteMask a s) = ((operand <<< shift a) &&& byteMask a s)

theorem lanes (p : Input) (packet operand : Word) (sz : wide p.size) (al : aligned p.addr p.size)
    (pos : positioned p.addr p.size packet operand) :
    result p.size p.cmd ((p.data.extractLsb' 0 64) >>> shift p.addr) (packet >>> shift p.addr) =
      result p.size p.cmd (ReservationNet.word p) operand := by
  simp only [wide,aligned,Sequence.aligned,positioned,byteMask,shift,result,ReservationNet.word,
    RVFI.extend,op,Word,Size] at *
  bv_decide

theorem event (b : Tiles) (q : File) (i : Inputs) (t : Ticket) {f}
    (cmd : (observe b q i t).kind = .amo f) :
    (observe b q i t).result = (stage (b t.hart) (q t.hart) (i t.hart)).data ∧
    AtomOrder.value (observe b q i t) = SailAtom.amo f (i t.hart).size
      (stage (b t.hart) (q t.hart) (i t.hart)).data t.operand := by
  have diff := (matching (c := (i t.hart).cmd) cmd).2.1
  have v : (observe b q i t).result = (stage (b t.hart) (q t.hart) (i t.hart)).data := by
    exact if_neg diff
  refine ⟨v,?_⟩
  simp only [AtomOrder.value,cmd,v]
  rfl

theorem data (b : Tiles) (q : File) (i : Inputs) (t : Ticket) {f} (packet : Word)
    (cmd : (observe b q i t).kind = .amo f)
    (sz : wide (i t.hart).size) (al : aligned (i t.hart).addr (i t.hart).size)
    (pos : positioned (i t.hart).addr (i t.hart).size packet t.operand) :
    let p := i t.hart
    rocket (mask p.addr p.size) p.cmd (p.data.extractLsb' 0 64) packet =
      merge p.addr p.size (p.data.extractLsb' 0 64) (AtomOrder.value (observe b q i t)) := by
  intro p
  have k : kind p.cmd = .amo f := cmd
  rw [active _ _ _ _ _ sz al,lanes p packet t.operand sz al pos,sail k,
    (event b q i t cmd).2,oldData _ _ _ al (matching k).2.2]

end SailBridge.AtomicWrite
