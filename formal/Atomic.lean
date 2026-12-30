import Std

/-! Architectural contracts for the atomic datapath at a 16-byte sector.
    The elaborator supplies each function under test from the linked RTL.
    Addresses are physical byte addresses. AXI CLR receives the bitwise
    complement of rs2 for AMOAND, and SWAP uses opcode 0x30. -/
namespace AtomicRTL

def delta (a : BitVec 32) : BitVec 128 :=
  (a.extractLsb' 0 4).setWidth 128 <<< 3

def laneMask (a : BitVec 32) (size : BitVec 4) : BitVec 128 :=
  (if size = 2 then 0xffffffff#128 else 0xffffffffffffffff#128) <<< delta a

def masked (old data : BitVec 128) (a : BitVec 32) (size : BitVec 4) : BitVec 128 :=
  let mask := laneMask a size
  (old &&& ~~~mask) ||| (data &&& mask)

-- Arithmetic operates at the ISA width, including wraparound and the
-- signed/unsigned ordering of the two comparisons. Outside the supported
-- encodings the result is immaterial and we use the SWAP value.
def execute {w : Nat} (x y : BitVec w) (op : BitVec 6) : BitVec w :=
  if op = 0x20 then x + y
  else if op = 0x21 then x &&& y
  else if op = 0x22 then x ^^^ y
  else if op = 0x23 then x ||| y
  else if op = 0x24 then (if x.slt y then y else x)
  else if op = 0x25 then (if x.slt y then x else y)
  else if op = 0x26 then (if x.ult y then y else x)
  else if op = 0x27 then (if x.ult y then x else y)
  else y

def architectural (old operand : BitVec 128) (addr : BitVec 32)
    (size : BitVec 4) (op : BitVec 6) : BitVec 128 :=
  let x := old >>> delta addr
  let y := (if op = 0x21 then ~~~operand else operand) >>> delta addr
  let z := if size = 2 then (execute (x.setWidth 32) (y.setWidth 32) op).setWidth 128
           else (execute (x.setWidth 64) (y.setWidth 64) op).setWidth 128
  (old &&& ~~~(laneMask addr size)) ||| (z <<< delta addr)

def ImplementsALU
    (modified : BitVec 128 → BitVec 128 → BitVec 32 → BitVec 4 → BitVec 6 → BitVec 128) : Prop :=
  ∀ (old operand : BitVec 128) (addr : BitVec 32) (size : BitVec 4) (op : BitVec 6),
    (size = 2 ∨ size = 3) →
    (addr.extractLsb' 0 2 = 0 ∧ (size = 3 → addr.getLsbD 2 = false)) →
    masked old (modified old operand addr size op) addr size =
      architectural old operand addr size op

-- Byte strobes are relative to one eight-byte AXI beat, then widened to
-- a sixteen-byte sector. Expansion connects the strobe contract to the
-- bit mask used in the ISA-level postcondition.
def strobes (size : BitVec 3) (addr : BitVec 32) : BitVec 16 :=
  (if size = 2 then 0xf#16 else 0xff#16) <<< addr.extractLsb' 0 4

def axiStrobe (size : BitVec 3) (addr : BitVec 32) : BitVec 8 :=
  (if size = 2 then 0xf#8 else 0xff#8) <<< addr.extractLsb' 0 3

theorem enabled_byte (size : BitVec 3) (addr : BitVec 32) (byteIndex : BitVec 4) :
    (laneMask addr (0#1 ++ size) >>> (byteIndex.setWidth 128 <<< 3)).extractLsb' 0 8 =
    BitVec.replicate 8 ((strobes size addr >>> byteIndex).extractLsb' 0 1) := by
  unfold laneMask delta strobes
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def supported (write lockBit : BitVec 1) (op : BitVec 6) : Prop :=
  (lockBit = 1 ∧ (write = 0 ∨ op = 0)) ∨
  (write = 1 ∧ lockBit = 0 ∧ ((32 ≤ op ∧ op ≤ 39) ∨ op = 48))

abbrev Issue := BitVec 1 → BitVec 1 → BitVec 1 → BitVec 64 → BitVec 3 → BitVec 2 → BitVec 6 →
                BitVec 8 → BitVec 64 → BitVec 8 → BitVec 1 → BitVec 192

-- A single aligned RV64A command reaching issue allocates a source,
-- reserves the required read/write results and transfers the right operand.
def IssuesAtomics (issue : Issue) : Prop :=
  ∀ (wr lk : BitVec 1) (a : BitVec 32) (sz : BitVec 3) (burst : BitVec 2)
    (op : BitVec 6) (data : BitVec 64),
    supported wr lk op → a.getLsbD 31 = true →
    (sz = 2 ∨ sz = 3) → (burst = 0 ∨ burst = 1) →
    (a.extractLsb' 0 2 = 0 ∧ (sz = 3 → a.getLsbD 2 = false)) →
    issue 1 wr lk (0#32 ++ a) sz burst op (axiStrobe sz a) data 0 1 =
      let sc := wr &&& lk
      let kind := if lk = 1 then (if wr = 1 then 2#6 else 1#6) else op
      let tl := if sc = 1 then 1#3 else 4#3
      let payload := if wr = 1 then data ++ data else 0#128
      1#1 ++ (~~~sc) ++ wr ++ kind ++ tl ++ (0#1 ++ sz) ++ a ++ strobes sz a ++ payload

-- Conversely, every accepted first beat carrying a lock or ATOP must
-- be a supported operation in WT mode. Plain AXI never accepts a lock.
-- No partial write, multi-beat request or address alias may get through.
def OnlyValid (issue : Issue) : Prop :=
  ∀ (wt wr lk : BitVec 1) (a : BitVec 64) (sz : BitVec 3) (burst : BitVec 2)
    (op : BitVec 6) (data : BitVec 64) (mask len : BitVec 8) (last : BitVec 1),
    (lk = 1 ∨ (wr = 1 ∧ op ≠ 0)) →
    (issue wt wr lk a sz burst op mask data len last).getLsbD 191 = true →
    wt = 1 ∧ supported wr lk op ∧ len = 0 ∧ (burst = 0 ∨ burst = 1) ∧
    a.extractLsb' 32 32 = 0 ∧ a.getLsbD 31 = true ∧
    (sz = 2 ∨ sz = 3) ∧ a.extractLsb' 0 2 = 0 ∧ (sz = 3 → a.getLsbD 2 = false) ∧
    (wr = 1 → last = 1 ∧ mask = axiStrobe sz (a.setWidth 32))

abbrev Reply := BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 1 → BitVec 3 →
                BitVec 1 → BitVec 1 → BitVec 3 → BitVec 4 → BitVec 2 → BitVec 128 → BitVec 68

-- Status is sampled on the D handshake. Both queue inputs report SLVERR
-- on malformed or denied replies, EXOKAY exclusively on successful LR/SC,
-- and OKAY on a failed SC. AMOs return the pre-store beat.
def DecodesReply (reply : Reply) : Prop :=
  ∀ (wr amo lk ok upper : BitVec 1) (size : BitVec 3) (denied corrupt : BitVec 1)
    (opcode : BitVec 3) (returned : BitVec 4) (param : BitVec 2) (old : BitVec 128),
    reply wr amo lk ok upper size denied corrupt opcode returned param old =
      let code := if wr = 1 ∧ amo = 0 then 0#3 else 1#3
      let good := denied = 0 ∧ corrupt = 0 ∧ opcode = code ∧ returned = 0#1 ++ size ∧ param = 0
      let status := if good then (if lk = 1 ∧ ok = 1 then 1#2 else 0#2) else 2#2
      let data := if upper = 1 then old.extractLsb' 64 64 else old.extractLsb' 0 64
      status ++ status ++ (if good then data else 0#64)


def byteAt (data : BitVec 128) (index : BitVec 4) : BitVec 8 :=
  (data >>> (index.setWidth 128 <<< 3)).extractLsb' 0 8

-- An AXI W beat selects bytes with the same strobe bit as the corresponding
-- half of the 16-byte sector. Arbitrary data in disabled lanes is immaterial.
def commitByte (old data : BitVec 128) (mask : BitVec 16) (index : BitVec 4) : BitVec 8 :=
  if (mask >>> index).extractLsb' 0 1 = 1 then byteAt data index else byteAt old index

theorem commits_masked (old data : BitVec 128) (addr : BitVec 32) (size : BitVec 3)
    (index : BitVec 4) :
    commitByte old data (strobes size addr) index =
      byteAt (masked old data addr (0#1 ++ size)) index := by
  have h := enabled_byte size addr index
  unfold commitByte masked byteAt
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Compose the A-channel packet with the ALU and the sector's byte enables.
-- For any enabled or disabled byte the resulting memory value is exactly
-- the ISA-level effect on the addressed W/D lane.
def AtomicWrites (issue : Issue)
    (modify : BitVec 128 → BitVec 128 → BitVec 32 → BitVec 4 → BitVec 6 → BitVec 128) : Prop :=
  ∀ (old : BitVec 128) (a : BitVec 32) (sz : BitVec 3) (burst : BitVec 2)
    (op : BitVec 6) (data : BitVec 64) (index : BitVec 4),
    supported 1 0 op → a.getLsbD 31 = true →
    (sz = 2 ∨ sz = 3) → (burst = 0 ∨ burst = 1) →
    (a.extractLsb' 0 2 = 0 ∧ (sz = 3 → a.getLsbD 2 = false)) →
    let cmd := issue 1 1 0 (0#32 ++ a) sz burst op (axiStrobe sz a) data 0 1
    let result := modify old (cmd.extractLsb' 0 128) (cmd.extractLsb' 144 32)
                             (cmd.extractLsb' 176 4) (cmd.extractLsb' 183 6)
    commitByte old result (cmd.extractLsb' 128 16) index =
      byteAt (architectural old (data ++ data) a (0#1 ++ sz) op) index

theorem atomic_writes {issue modify} (hr : IssuesAtomics issue) (hm : ImplementsALU modify) :
    AtomicWrites issue modify := by
  unfold AtomicWrites
  intro old a sz burst op data index hk hram hsz hb ha
  rw [hr 1 0 a sz burst op data hk hram hsz hb ha]
  dsimp only
  simp
  have size : 0#1 ++ sz = 2 ∨ 0#1 ++ sz = 3 := by
    rcases hsz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have align : 0#1 ++ sz = 3 → a.getLsbD 2 = false := by
    rcases hsz with rfl | rfl
    · exact fun h => False.elim ((by decide : 0#1 ++ 2#3 ≠ 3) h)
    · exact fun _ => ha.2 rfl
  rw [← hm old (data ++ data) a (0#1 ++ sz) op size ⟨ha.1, align⟩, ← commits_masked]
  congr 2 <;> bv_decide

end AtomicRTL
