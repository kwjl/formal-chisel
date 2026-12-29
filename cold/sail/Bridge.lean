import LeanRV64D.InstsEnd
import RVFI

/-! Theorems over the translated Sail definitions and the same RVFI source
    that the native RTL checks use. The Lean versions have separate object
    paths. No Lean object is shared between toolchains. -/
noncomputable section
namespace SailBridge
open LeanRV64D LeanRV64D.Functions

abbrev ALU := BitVec 1 → BitVec 5 → BitVec 64 → BitVec 64 → BitVec 64

-- Keep Sail's actual register reads, x0 behavior, destination write,
-- exceptions and return code. Replace just the combinational result.
def rtype (alu : ALU) (fn : BitVec 5) (rs1 rs2 rd : regidx) : SailM ExecutionResult := do
  let result ← do
    let x ← rX_bits rs1
    let y ← rX_bits rs2
    pure (alu 1 fn y x)
  wX_bits rd result
  pure RETIRE_SUCCESS

theorem add (alu : ALU) (ok : ∀ x y, alu 1 0 y x = x + y) (rs1 rs2 rd : regidx) :
    execute_RTYPE rs2 rs1 rd .ADD = rtype alu 0 rs1 rs2 rd := by
  simp only [execute_RTYPE,rtype, ok, bind_assoc, pure_bind]

theorem sub (alu : ALU) (ok : ∀ x y, alu 1 10 y x = x - y) (rs1 rs2 rd : regidx) :
    execute_RTYPE rs2 rs1 rd .SUB = rtype alu 10 rs1 rs2 rd := by
  simp only [execute_RTYPE,rtype, ok, bind_assoc, pure_bind]

theorem xor (alu : ALU) (ok : ∀ x y, alu 1 4 y x = x ^^^ y) (rs1 rs2 rd : regidx) :
    execute_RTYPE rs2 rs1 rd .XOR = rtype alu 4 rs1 rs2 rd := by
  simp only [execute_RTYPE,rtype, ok, bind_assoc, pure_bind]

theorem bor (alu : ALU) (ok : ∀ x y, alu 1 6 y x = x ||| y) (rs1 rs2 rd : regidx) :
    execute_RTYPE rs2 rs1 rd .OR = rtype alu 6 rs1 rs2 rd := by
  simp only [execute_RTYPE,rtype, ok, bind_assoc, pure_bind]

theorem band (alu : ALU) (ok : ∀ x y, alu 1 7 y x = x &&& y) (rs1 rs2 rd : regidx) :
    execute_RTYPE rs2 rs1 rd .AND = rtype alu 7 rs1 rs2 rd := by
  simp only [execute_RTYPE,rtype, ok, bind_assoc, pure_bind]

def width (s : BitVec 2) : Nat :=
  if s = 0 then 1 else if s = 1 then 2 else if s = 2 then 4 else 8

def payload (d : BitVec 64) (s : BitVec 2) : BitVec (8 * width s) :=
  d.extractLsb' 0 (8 * width s)

private theorem mask (hi n : Nat) (d : BitVec (hi+n)) :
    d &&& (BitVec.allOnes n).setWidth (hi+n) =
      (d.extractLsb' 0 n).zeroExtend (hi+n) := by
  rw [BitVec.and_setWidth_allOnes, ← BitVec.setWidth_eq_extractLsb' (by omega)]
  ext i h
  simp only [BitVec.getElem_append, BitVec.zeroExtend, BitVec.getElem_setWidth]
  split <;> simp_all

theorem extension (d : BitVec 64) (s : BitVec 2) (u : Bool) :
    RVFI.extend d s u = extend_value u (payload d s) := by
  have split : ∀ x : BitVec 2, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases split s with h|h|h|h <;> subst s <;> cases u
  · rfl
  · exact mask 56 8 d
  · rfl
  · exact mask 48 16 d
  · rfl
  · exact mask 32 32 d
  · change d = (d.extractLsb' 0 64).signExtend 64
    simp
  · change d = (d.extractLsb' 0 64).zeroExtend 64
    simp

theorem load_value {rtl sail : List RVFI.Event} (ok : RVFI.Agreement rtl sail)
    (i : Nat) {e : RVFI.Event} (at_i : rtl[i]? = some e) (ld : e.load) (nz : e.rd ≠ 0) :
    sail[i]? = some e ∧ e.rmask = RVFI.bytes e.size ∧
    e.value = extend_value e.unsigned (payload e.rdata e.size) := by
  obtain ⟨trace, mask, value⟩ := RVFI.load_result ok i at_i ld nz
  exact ⟨trace, mask, value.trans (extension _ _ _)⟩


open Sail.ConcurrencyInterfaceV1

abbrev State := SequentialState RegisterType trivialChoiceSource

-- Bind source, destination and immediate to instruction fields. The memory
-- translation and value are a separate obligation, explicit in load_step.
def immediate (e : RVFI.Event) := e.insn.extractLsb' 20 12
def base (e : RVFI.Event) : regidx := .Regidx (e.insn.extractLsb' 15 5)
def dest (e : RVFI.Event) : regidx := .Regidx (e.insn.extractLsb' 7 5)

def read (e : RVFI.Event) :=
  vmem_read (base e) (sign_extend (m := 64) (immediate e)) (width e.size)
    (.Load .Data) false false false

def commit (rd : regidx) (value : BitVec 64) : SailM ExecutionResult := do
  wX_bits rd value
  pure RETIRE_SUCCESS

theorem load_ok (imm : BitVec 12) (src rd : regidx) (s : BitVec 2) (u : Bool)
    (data : BitVec (8 * width s)) (pre post : State)
    (mem : vmem_read src (sign_extend (m := 64) imm) (width s) (.Load .Data)
      false false false pre = .ok (.Ok data) post) :
    execute_LOAD imm src rd u (width s) pre = commit rd (extend_value u data) post := by
  unfold execute_LOAD
  have legal : ∀ k : BitVec 2, (width k ≤b Functions.xlen_bytes) = true := by decide
  simp only [PreSail.assert, legal, if_true, pure_bind]
  change (EStateM.bind _ _) pre = _
  unfold EStateM.bind
  rw [mem]
  rfl

-- The successful generated Sail load has the same complete action on
-- registers as committing the checked RVFI value. An x0 write is inert.
theorem load_step {rtl sail : List RVFI.Event} (ok : RVFI.Agreement rtl sail)
    (i : Nat) {e : RVFI.Event} (at_i : rtl[i]? = some e) (ld : e.load)
    (pre post : State) (memory : read e pre = .ok (.Ok (payload e.rdata e.size)) post) :
    execute_LOAD (immediate e) (base e) (dest e) e.unsigned (width e.size) pre =
      commit (.Regidx e.rd) e.value post := by
  have rd : e.rd = e.insn.extractLsb' 7 5 := by
    have check := RVFI.at_order rtl 0 i ok.2.1 at_i
    unfold RVFI.Event.load at ld
    simp only [RVFI.Event.check, ld, beq_self_eq_true, if_true, Bool.and_eq_true,
      beq_iff_eq] at check
    exact check.2.1.1.1.2
  rw [load_ok _ _ _ _ _ _ _ _ memory, dest, ← rd]
  by_cases nz : e.rd = 0
  · rw [nz]
    rfl
  · rw [← (load_value ok i at_i ld nz).2.2]

def itype (alu : ALU) (imm : BitVec 12) (rs1 rd : regidx) : SailM ExecutionResult := do
  let x ← rX_bits rs1
  wX_bits rd (alu 1 0 (imm.signExtend 64) x)
  pure RETIRE_SUCCESS

theorem addi (alu : ALU) (ok : ∀ x y, alu 1 0 y x = x + y)
    (imm : BitVec 12) (rs1 rd : regidx) :
    execute_ITYPE imm rs1 rd .ADDI = itype alu imm rs1 rd := by
  simp only [execute_ITYPE, itype, ok, sign_extend, Sail.BitVec.signExtend,
    bind_assoc, pure_bind]

def storeImm (e : RVFI.Event) : BitVec 12 :=
  e.insn.extractLsb' 25 7 ++ e.insn.extractLsb' 7 5

def second (e : RVFI.Event) : regidx := .Regidx (e.insn.extractLsb' 20 5)

def write (e : RVFI.Event) :=
  vmem_write (base e) (sign_extend (m := 64) (storeImm e)) (width e.size)
    (payload e.wdata e.size) (.Store .Data) false false false

private theorem store_ok (imm : BitVec 12) (src src2 : regidx) (s : BitVec 2)
    (v d : BitVec 64) (pre mid post : State) (success : Bool)
    (readReg : rX_bits src2 pre = .ok v mid)
    (bytes : payload v s = payload d s)
    (mem : vmem_write src (sign_extend (m := 64) imm) (width s) (payload d s)
      (.Store .Data) false false false mid = .ok (.Ok success) post) :
    execute_STORE imm src2 src (width s) pre = .ok RETIRE_SUCCESS post := by
  unfold execute_STORE
  have legal : ∀ k : BitVec 2, (width k ≤b Functions.xlen_bytes) = true := by decide
  simp only [PreSail.assert, legal, if_true, pure_bind]
  change (EStateM.bind _ _) pre = _
  unfold EStateM.bind
  rw [readReg]
  have eq : BitVec.setWidth (8 * width s)
      (Sail.BitVec.extractLsb v ((width s : Int) * 8 - 1).toNat 0) = payload v s := by
    have split : ∀ x : BitVec 2, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases split s with h|h|h|h <;> subst s <;> rfl
  change (EStateM.bind _ _) mid = _
  unfold EStateM.bind
  rw [eq, bytes, mem]
  rfl

-- The store observation agrees with the generated execution when the
-- source register supplies the active bytes and vmem_write returns .Ok.
theorem store_step {rtl sail : List RVFI.Event} (ok : RVFI.Agreement rtl sail)
    (i : Nat) {e : RVFI.Event} (at_i : rtl[i]? = some e) (st : e.store)
    (pre mid post : State) (v : BitVec 64) (success : Bool)
    (src : rX_bits (second e) pre = .ok v mid)
    (bytes : payload v e.size = payload e.wdata e.size)
    (memory : write e mid = .ok (.Ok success) post) :
    sail[i]? = some e ∧ e.wmask = RVFI.bytes e.size ∧
    execute_STORE (storeImm e) (second e) (base e) (width e.size) pre =
      .ok RETIRE_SUCCESS post := by
  have check := RVFI.at_order rtl 0 i ok.2.1 at_i
  unfold RVFI.Event.store at st
  have no : (35 : BitVec 7) ≠ 3 := by decide
  simp only [RVFI.Event.check, st, Bool.and_eq_true, beq_iff_eq, no, if_false, if_true] at check
  exact ⟨(RVFI.retirement ok i at_i).1,check.2.1.1.1.1.2,
    store_ok _ _ _ _ _ _ _ _ _ _ src bytes memory⟩

end SailBridge

#print axioms SailBridge.add
#print axioms SailBridge.sub
#print axioms SailBridge.xor
#print axioms SailBridge.bor
#print axioms SailBridge.band
#print axioms SailBridge.addi
#print axioms SailBridge.load_value
#print axioms SailBridge.load_step
#print axioms SailBridge.store_step
