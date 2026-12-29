import Bridge

/-! Single-hart RV64 retirement refinement. The decoder consumes
    only instruction bits. The predictor consumes only architectural state
    and the instruction. An unsupported opcode fails the certificate. -/
noncomputable section
namespace SailBridge.Sequence
open RVFI LeanRV64D LeanRV64D.Functions

inductive Op where
  | add | sub | xor | bor | band | addi | slli | auipc | bne | jalr | jal | ld | st | bad
  deriving DecidableEq

def decode (i : BitVec 32) : Op :=
  let f := i &&& 0xfe00707f
  let g := i &&& 0x707f
  if f = 0x33 then .add else if f = 0x40000033 then .sub else
  if f = 0x4033 then .xor else if f = 0x6033 then .bor else if f = 0x7033 then .band else
  if g = 0x13 then .addi else if i &&& 0xfc00707f = 0x1013 then .slli else
  if i &&& 0x7f = 0x17 then .auipc else if g = 0x1063 then .bne else
  if i &&& 0x7fff = 0x67 then .jalr else if i = 0x6f then .jal else
  if i &&& 0x7f = 0x03 ∧ g ≠ 0x7003 then .ld else
  if i &&& 0x407f = 0x23 then .st else .bad

structure Machine where
  pc : BitVec 64
  reg : BitVec 5 → BitVec 64
  mem : BitVec 61 → BitVec 64

def reset : Machine := ⟨0x10000, fun _ => 0, fun _ => 0⟩

def x (m : Machine) (e : Event) := m.reg (e.insn.extractLsb' 15 5)
def y (m : Machine) (e : Event) := m.reg (e.insn.extractLsb' 20 5)
def upper (e : Event) := e.insn.extractLsb' 12 20
def shift (e : Event) := e.insn.extractLsb' 20 6
def branch (e : Event) : BitVec 13 :=
  e.insn.extractLsb' 31 1 ++ e.insn.extractLsb' 7 1 ++ e.insn.extractLsb' 25 6 ++
    e.insn.extractLsb' 8 4 ++ 0#1
def index (a : BitVec 64) := a.extractLsb' 3 61
def lane (a : BitVec 64) := a.extractLsb' 0 3 ++ 0#3

inductive Effect where
  | reg (v : BitVec 64)
  | load (a d : BitVec 64)
  | store (a d : BitVec 64)
  | jump (target : BitVec 64)
  | skip
  | bad

def predict (m : Machine) (e : Event) : Op → Effect
  | .add => .reg (x m e + y m e)
  | .sub => .reg (x m e - y m e)
  | .xor => .reg (x m e ^^^ y m e)
  | .bor => .reg (x m e ||| y m e)
  | .band => .reg (x m e &&& y m e)
  | .addi => .reg (x m e + (immediate e).signExtend 64)
  | .slli => .reg (x m e <<< shift e)
  | .auipc => .reg (m.pc + (upper e ++ 0#12).signExtend 64)
  | .bne => if x m e != y m e then .jump (m.pc + (branch e).signExtend 64) else .skip
  | .jalr => .jump (Sail.BitVec.update (x m e + (immediate e).signExtend 64) 0 0)
  | .jal => .jump (m.pc + (0#21).signExtend 64)
  | .ld =>
    let a := x m e + (immediate e).signExtend 64
    .load a (RVFI.extend (m.mem (index a) >>> lane a) e.size true)
  | .st => .store (x m e + (storeImm e).signExtend 64) (y m e)
  | .bad => .bad

def effect (m : Machine) (e : Event) := predict m e (decode e.insn)

-- The upper 61 bits select a doubleword. Natural alignment ensures
-- that all bytes of one accepted access fall within that doubleword.
def aligned (a : BitVec 64) (size : BitVec 2) : Bool :=
  a.extractLsb' 0 3 &&& ((1#3 <<< size) - 1) == 0

def visible (rd : BitVec 5) (v : BitVec 64) := if rd = 0 then 0 else v

def matchesEffect (m : Machine) (e : Event) : Effect → Bool :=
  let rd := e.insn.extractLsb' 7 5
  let blank : Event := ⟨e.order,m.pc,e.insn,0,0,0,0,0,0,0⟩
  fun
  | .reg v => decide (e = {blank with rd, value := visible rd v})
  | .load a d => aligned a e.size &&
      decide (e = {blank with
        rd, value := visible rd (RVFI.extend d e.size e.unsigned),
        addr := a, rmask := bytes e.size, rdata := d})
  | .store a d => aligned a e.size &&
      decide (e = {blank with addr := a, wmask := bytes e.size, wdata := RVFI.extend d e.size true})
  | .jump t => Sail.BitVec.access t 0 == 0#1 && decide (e = blank)
  | .skip => decide (e = blank)
  | .bad => false

def advance (m : Machine) (e : Event) : Machine :=
  let pc := match effect m e with | .jump t => t | _ => e.pc + 4
  let regs := fun r => if r ≠ 0 ∧ e.rd = r then e.value else m.reg r
  let mem := fun k =>
    if e.wmask = 0 ∨ k ≠ index e.addr then m.mem k else
      (m.mem k &&& ~~~(RVFI.extend (-1) e.size true <<< lane e.addr)) ||| (e.wdata <<< lane e.addr)
  ⟨pc,regs,mem⟩

theorem untouched (m : Machine) (e : Event) (k : BitVec 61) (other : k ≠ index e.addr) :
    (advance m e).mem k = m.mem k := by
  simp only [advance, if_pos (Or.inr other : e.wmask = 0 ∨ k ≠ index e.addr)]

def checks (m : Machine) : List Event → Bool
  | [] => true
  | e :: es => matchesEffect m e (effect m e) && checks (advance m e) es

def action (e : Event) : Op → SailM ExecutionResult
  | .add => execute_RTYPE (second e) (base e) (dest e) .ADD
  | .sub => execute_RTYPE (second e) (base e) (dest e) .SUB
  | .xor => execute_RTYPE (second e) (base e) (dest e) .XOR
  | .bor => execute_RTYPE (second e) (base e) (dest e) .OR
  | .band => execute_RTYPE (second e) (base e) (dest e) .AND
  | .addi => execute_ITYPE (immediate e) (base e) (dest e) .ADDI
  | .slli => execute_SHIFTIOP (shift e) (base e) (dest e) .SLLI
  | .auipc => execute_UTYPE (upper e) (dest e) .AUIPC
  | .bne => execute_BTYPE (branch e) (second e) (base e) .BNE
  | .jalr => execute_JALR (immediate e) (base e) (.Regidx 0)
  | .jal => execute_JAL 0 (.Regidx 0)
  | .ld => execute_LOAD (immediate e) (base e) (dest e) e.unsigned (width e.size)
  | .st => execute_STORE (storeImm e) (second e) (base e) (width e.size)
  | .bad => throw Sail.Error.Unreachable

-- These are input/platform conditions, never an assumption about the
-- observed rd value, the branch outcome, or the instruction result.
structure Control (m : Machine) (e : Event) (s : State) : Prop where
  pc : readReg .PC s = .ok m.pc s
  link : get_next_pc () s = .ok (m.pc + 4) s
  noCFI : update_elp_state (base e) s = .ok () s

structure Inputs (m : Machine) (e : Event) (s : State) : Prop extends Control m e s where
  src : rX_bits (base e) s = .ok (x m e) s
  src2 : rX_bits (second e) s = .ok (y m e) s

def Platform (e : Event) (s t : State) : Effect → Prop
  | .load _ d => read e s = .ok (.Ok (payload d e.size)) t
  | .store _ d =>
    vmem_write (base e) (sign_extend (m := 64) (storeImm e)) (width e.size)
      (payload d e.size) (.Store .Data) false false false s = .ok (.Ok true) t
  | .jump target => jump_to target s = .ok RETIRE_SUCCESS t
  | _ => t = s

def applyEffect (e : Event) : Effect → SailM ExecutionResult
  | .reg v => commit (dest e) v
  | .load _ d => commit (dest e) (RVFI.extend d e.size e.unsigned)
  | .bad => throw Sail.Error.Unreachable
  | _ => pure RETIRE_SUCCESS

theorem bind_ok {α β : Type} {a : SailM α} {s t : State} {v : α}
    (ha : a s = .ok v t) (k : α → SailM β) :
    (a >>= k) s = k v t := by
  change (EStateM.bind _ _) s = _
  unfold EStateM.bind
  rw [ha]

set_option maxHeartbeats 600000
theorem implements (m : Machine) (e : Event) (s t : State) (op : Op)
    (i : Inputs m e s) (p : Platform e s t (predict m e op)) :
    action e op s = applyEffect e (predict m e op) t := by
  cases op
  case add | sub | xor | bor | band | addi | slli | auipc =>
    change t = s at p
    subst t
    simp only [action, execute_RTYPE, execute_ITYPE, execute_UTYPE, execute_SHIFTIOP,
      bind_assoc, pure_bind, get_arch_pc, bind_ok i.src, bind_ok i.src2, bind_ok i.pc]
    first
    | rfl
    | rw [show Sail.BitVec.extractLsb (shift e) ((Functions.log2_xlen : Int) - 1).toNat 0 =
        shift e from BitVec.extractLsb'_eq_self]
      rfl
  case bne =>
    simp only [action, execute_BTYPE, bind_assoc, pure_bind, bind_ok i.src, bind_ok i.src2]
    simp only [predict] at p ⊢
    split <;> rename_i h <;> simp only [h, if_true, if_false, Bool.false_eq_true] at p ⊢
    · rw [bind_ok i.pc]; exact p
    · rw [show t = s from p]; rfl
  case jalr =>
    simp only [action, execute_JALR, pure_bind, bind_ok i.noCFI, bind_ok i.link,
      bind_ok i.src]
    change jump_to _ s = .ok RETIRE_SUCCESS t at p
    erw [bind_ok p]
    rfl
  case jal =>
    simp only [action, execute_JAL, bind_ok i.link, bind_ok i.pc]
    change jump_to _ s = .ok RETIRE_SUCCESS t at p
    erw [bind_ok p]
    rfl
  case ld =>
    simp only [predict, Platform, read] at p
    simp only [action, predict, applyEffect]
    rw [extension]
    exact load_ok _ _ _ _ _ _ _ _ p
  case st =>
    exact store_ok _ _ _ _ _ _ _ _ _ _ i.src2 rfl p
  case bad =>
    rw [show t = s from p]; rfl

-- After the platform action (including jump_to), the sole remaining
-- state change is precisely the *recorded* register commit. x0 is inert.
theorem observed (m : Machine) (e : Event) (a : Effect)
    (h : matchesEffect m e a = true) :
    applyEffect e a = commit (.Regidx e.rd) e.value := by
  cases a <;> simp only [matchesEffect, Bool.and_eq_true, decide_eq_true_eq,
    Bool.false_eq_true, applyEffect] at h ⊢
  case reg v =>
    rw [show e.rd = e.insn.extractLsb' 7 5 from congrArg Event.rd h,
        show e.value = visible (e.insn.extractLsb' 7 5) v from congrArg Event.value h]
    unfold dest visible
    split <;> rename_i z
    · rw [z]; rfl
    · rfl
  case load a d =>
    rw [show e.rd = e.insn.extractLsb' 7 5 from congrArg Event.rd h.2,
        show e.value = visible (e.insn.extractLsb' 7 5) (RVFI.extend d e.size e.unsigned)
          from congrArg Event.value h.2]
    unfold dest visible
    split <;> rename_i z
    · rw [z]; rfl
    · rfl
  case store | jump =>
    rw [show e.rd = 0 from congrArg Event.rd h.2]; rfl
  case skip =>
    rw [show e.rd = 0 from congrArg Event.rd h]; rfl

theorem pc_matches {m : Machine} {e : Event} {a : Effect}
    (h : matchesEffect m e a = true) : e.pc = m.pc := by
  cases a <;> simp only [matchesEffect, Bool.and_eq_true, decide_eq_true_eq,
    Bool.false_eq_true] at h
  all_goals first | exact congrArg Event.pc h | exact congrArg Event.pc h.2

-- Relate all integer registers to Sail's dependent register map. The
-- finite cases check the generated rX_bits/wX_bits index mapping and
-- callback behavior. Map insertion handles aliasing without 32×32 cases.
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
def intReg (n : BitVec 5) : Register :=
  -- Zero bypasses the lookup and never inserts into the map.
  match n.toNat with
  | 1 => .x1
  | 2 => .x2
  | 3 => .x3
  | 4 => .x4
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 8 => .x8
  | 9 => .x9
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | 14 => .x14
  | 15 => .x15
  | 16 => .x16
  | 17 => .x17
  | 18 => .x18
  | 19 => .x19
  | 20 => .x20
  | 21 => .x21
  | 22 => .x22
  | 23 => .x23
  | 24 => .x24
  | 25 => .x25
  | 26 => .x26
  | 27 => .x27
  | 28 => .x28
  | 29 => .x29
  | 30 => .x30
  | _ => .x31

private theorem regType (k : BitVec 5) : RegisterType (intReg k) = BitVec 64 := by
  unfold intReg
  split <;> rfl

private theorem injective : ∀ i j : BitVec 5, i ≠ 0 → j ≠ 0 → intReg i = intReg j → i = j := by
  decide

private theorem split5 : ∀ k : BitVec 5,
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
    k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
    k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by decide

def encode (k : BitVec 5) (v : BitVec 64) : RegisterType (intReg k) :=
  cast (regType k).symm v

def readX (k : BitVec 5) (s : State) :=
  if k = 0 then some 0 else (s.regs.get? (intReg k)).map (cast (regType k))

def install (k : BitVec 5) (v : BitVec 64) (s : State) : State :=
  if k = 0 then s else {s with regs := s.regs.insert (intReg k) (encode k v)}

theorem commit_eq (k : BitVec 5) (v : BitVec 64) (s : State) :
    commit (.Regidx k) v s = .ok RETIRE_SUCCESS (install k v s) := by
  rcases split5 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem read_eq (k : BitVec 5) (s : State) (v : BitVec 64)
    (h : readX k s = some v) : rX_bits (.Regidx k) s = .ok v s := by
  by_cases z : k = 0
  · subst k; simp [readX] at h; subst v; rfl
  · simp only [readX, if_neg z, Option.map_eq_some_iff] at h
    obtain ⟨r, rd, rfl⟩ := h
    have g : ((do let a ← readReg (intReg k); pure (cast (regType k) a)) : SailM (BitVec 64)) s =
        .ok (cast (regType k) r) s := by
      unfold readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
      simp only [bind_assoc]
      have hget : (get : SailM State) s = .ok s s := rfl
      rw [bind_ok hget, rd]
      rfl
    rcases split5 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact g

theorem installed (k j : BitVec 5) (v : BitVec 64) (s : State) :
    readX j (install k v s) = if j ≠ 0 ∧ k = j then some v else readX j s := by
  by_cases h : j = 0
  · simp [readX,h]
  by_cases z : k = 0
  · simp only [install,z, if_true, Ne.symm h,and_false, if_false]
  by_cases same : k = j
  · subst k
    rw [if_pos (And.intro h (Eq.refl j))]
    simp only [readX, install, if_neg h, Std.ExtDHashMap.get?_insert_self]
    simp [encode]
  · have ne : intReg k ≠ intReg j := fun e => same (injective k j z h e)
    simp only [readX,install,if_neg h,if_neg z,same,and_false,if_false,Std.ExtDHashMap.get?_insert]
    simp [ne]

-- Parameterize just the integer result path. Every other instruction
-- continues to use the generated Sail implementation.
structure Correct (alu : ALU) : Prop where
  add : ∀ x y, alu 1 0 y x = x + y
  sub : ∀ x y, alu 1 10 y x = x - y
  xor : ∀ x y, alu 1 4 y x = x ^^^ y
  bor : ∀ x y, alu 1 6 y x = x ||| y
  band : ∀ x y, alu 1 7 y x = x &&& y

def withALU (alu : ALU) (e : Event) : Op → SailM ExecutionResult
  | .add => rtype alu 0 (base e) (second e) (dest e)
  | .sub => rtype alu 10 (base e) (second e) (dest e)
  | .xor => rtype alu 4 (base e) (second e) (dest e)
  | .bor => rtype alu 6 (base e) (second e) (dest e)
  | .band => rtype alu 7 (base e) (second e) (dest e)
  | .addi => itype alu (immediate e) (base e) (dest e)
  | op => action e op

theorem replace_alu {alu : ALU} (ok : Correct alu) (e : Event) (op : Op) :
    action e op = withALU alu e op := by
  cases op
  case add => exact add _ ok.add _ _ _
  case sub => exact sub _ ok.sub _ _ _
  case xor => exact xor _ ok.xor _ _ _
  case bor => exact bor _ ok.bor _ _ _
  case band => exact band _ ok.band _ _ _
  case addi => exact addi _ ok.add _ _ _
  all_goals rfl

def Registers (m : Machine) (s : State) := ∀ k, readX k s = some (m.reg k)
def Preserves (s t : State) := ∀ k, readX k t = readX k s

theorem preserved (m : Machine) (s t : State)
    (r : Registers m s) (p : Preserves s t) : Registers m t :=
  fun k => (p k).trans (r k)

theorem advance_registers (m : Machine) (e : Event) (t : State) (r : Registers m t) :
    Registers (advance m e) (install e.rd e.value t) := by
  intro k
  rw [installed, r]
  simp only [advance]
  split <;> rfl

-- `fetch` models the platform's transition between Sail instruction
-- bodies. The induction propagates the actual post-commit state. Neither
-- operand values nor the results of register writes are assumptions.
def Ready (fetch : State → State) (m : Machine) (s : State) : List Event → Prop
  | [] => True
  | e :: es =>
    Control m e s ∧ ∃ t, Platform e s t (effect m e) ∧ Preserves s t ∧
      let u := install e.rd e.value t
      Preserves u (fetch u) ∧ Ready fetch (advance m e) (fetch u) es

-- At every retirement both bodies terminate with precisely the state
-- obtained by committing the RVFI event after the platform action.
def Lockstep (alu : ALU) (fetch : State → State) (m : Machine) (s : State) :
    List Event → Prop
  | [] => True
  | e :: es => ∃ t u,
    matchesEffect m e (effect m e) = true ∧
    Platform e s t (effect m e) ∧
    commit (.Regidx e.rd) e.value t = .ok RETIRE_SUCCESS u ∧
    action e (decode e.insn) s = .ok RETIRE_SUCCESS u ∧
    withALU alu e (decode e.insn) s = .ok RETIRE_SUCCESS u ∧
    Registers (advance m e) u ∧ Lockstep alu fetch (advance m e) (fetch u) es

theorem simulate {alu : ALU} (ok : Correct alu) (fetch : State → State)
    (es : List Event) (m : Machine) (s : State)
    (check : checks m es = true) (regs : Registers m s) (env : Ready fetch m s es) :
    Lockstep alu fetch m s es := by
  induction es generalizing m s with
  | nil => exact True.intro
  | cons e es ih =>
    obtain ⟨matchE, rest⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨ctrl, t, plat, pres, noClobber, step⟩ := env
    have i : Inputs m e s := ⟨ctrl, read_eq _ _ _ (regs _), read_eq _ _ _ (regs _)⟩
    have written := commit_eq e.rd e.value t
    have same := implements m e s t (decode e.insn) i plat
    unfold effect at matchE
    rw [observed m e _ matchE, written] at same
    have next := advance_registers m e t (preserved _ _ _ regs pres)
    exact ⟨t, _, matchE, plat, written, same, (replace_alu ok e (decode e.insn) ▸ same),
      next, ih _ _ rest (preserved _ _ _ next noClobber) step⟩

-- Bind the retired words to the ROM and the independent program image.
-- The image is indexed by byte PC, including loop back-edges.
abbrev Image := List (BitVec 32)

def lookup (program : Image) (pc : BitVec 64) : Option (BitVec 32) :=
  if pc = 0x10000 then some 0x00100293 else
  if pc = 0x10004 then some 0x01f29293 else
  if pc = 0x10008 then some 0x00028067 else
  if pc < 0x80000000 ∨ pc.extractLsb' 0 2 ≠ 0 then none else
    program[(pc.toNat - 0x80000000) / 4]?

def fetched (program : Image) (rtl : List Event) : Bool :=
  rtl.all fun e => lookup program e.pc == some e.insn

def Refines (alu : ALU) (program : Image) (rtl sail : List Event) :=
  Agreement rtl sail ∧ fetched program rtl = true ∧ checks reset rtl = true ∧
    ∀ fetch s, Registers reset s → Ready fetch reset s rtl → Lockstep alu fetch reset s rtl

theorem refine {alu : ALU} (ok : Correct alu) {program : Image} {rtl sail : List Event}
    (agree : Agreement rtl sail) (image : fetched program rtl = true)
    (check : checks reset rtl = true) :
    Refines alu program rtl sail :=
  ⟨agree, image, check, fun fetch s => simulate ok fetch rtl reset s check⟩

end SailBridge.Sequence

#print axioms SailBridge.Sequence.refine
