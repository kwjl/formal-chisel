import MachineState

/-! Execute the static program using Sail's decoder and dispatcher.
    The simulator takes no expected event or architectural result as input. -/
noncomputable section
namespace SailBridge.Sequence
open RVFI LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def boot : Image := [0x00100293, 0x01f29293, 0x00028067]

def DecodedImage (program : Image) := ∀ w ∈ boot ++ program, Decoded w

-- The caller supplies only the program words. The kernel checks each
-- instruction by reducing the generated decoder and execute dispatcher.
macro "sail_image " image:term : tactic => `(tactic|
  (intro w hw
   simp only [boot, $image:term, List.cons_append, List.nil_append,
     List.mem_cons, List.not_mem_nil, or_false] at hw
   repeat' rcases hw with rfl|hw
   all_goals try subst w
   all_goals sail_decode))

theorem DecodedImage.get {program : Image} (d : DecodedImage program)
    {pc : BitVec 64} {w : BitVec 32} (atPC : lookup program pc = some w) :
    Decoded w := by
  apply d
  unfold lookup at atPC
  split at atPC
  · cases atPC; simp [boot]
  split at atPC
  · cases atPC; simp [boot]
  split at atPC
  · cases atPC; simp [boot]
  split at atPC
  · contradiction
  exact List.mem_append_right _ (List.mem_of_getElem? atPC)

def step (program : Image) : SailM Unit := do
  let pc ← get_arch_pc ()
  match lookup program pc with
  | none => throw Sail.Error.Unreachable
  | some w =>
    match ← execute (← ext_decode w) with
    | .Retire_Success () => advancePC
    | _ => throw Sail.Error.Unreachable

def run (program : Image) : Nat → SailM Unit
  | 0 => pure ()
  | n + 1 => do step program; run program n

-- The remaining platform interface concerns only successful virtual
-- memory operations. No assumption is needed for a jump or a fetch.
def MemoryFrame (s t : State) :=
  Preserves s t ∧ Profile t ∧ t.regs.get? .nextPC = s.regs.get? .nextPC

def Stage (e : Event) (s t : State) : Effect → Prop
  | .load a d => Platform e s t (.load a d) ∧ MemoryFrame s t
  | .store a d => Platform e s t (.store a d) ∧ MemoryFrame s t
  | .jump target => t = {s with regs := s.regs.insert .nextPC target}
  | _ => t = s

def MemoryReady (m : Machine) (s : State) : List Event → Prop
  | [] => True
  | e :: es => ∃ t, Stage e s t (effect m e) ∧
      MemoryReady (advance m e) (nextState (install e.rd e.value t)) es

def NoMemory (m : Machine) (e : Event) : Prop :=
  match effect m e with
  | .load .. | .store .. => False
  | _ => True

theorem pure_stage (m : Machine) (e : Event) (s : State) (h : NoMemory m e) :
    ∃ t, Stage e s t (effect m e) := by
  unfold NoMemory at h
  generalize effect m e = a at *
  cases a <;> first | contradiction | exact ⟨_, rfl⟩

private theorem stage_ok {m : Machine} {e : Event} {s t : State}
    (start : StateOK m s) (check : matchesEffect m e (effect m e) = true)
    (staged : Stage e s t (effect m e)) :
    Platform e s t (effect m e) ∧ Preserves s t ∧ Profile t ∧
    t.regs.get? .nextPC = some (advance m e).pc := by
  have pc := pc_matches check
  simp only [advance]
  generalize effect m e = a at check staged ⊢
  cases a
  case jump target =>
    simp only [Stage] at staged
    subst t
    have even := Bool.and_eq_true_iff.mp check
    exact ⟨start.profile.jump target (beq_iff_eq.mp even.1), redirected start.profile target⟩
  case load | store =>
    obtain ⟨p, pres, profile, next⟩ := staged
    rw [pc]
    exact ⟨p, pres, profile, next.trans start.next⟩
  all_goals
    change t = s at staged
    subst t
    rw [pc]
    exact ⟨rfl, fun _ => rfl, start.profile, start.next⟩

-- Postconditions at the retirement boundary. The CPU-specific term uses
-- the translated product ALU with the proved control selection for this
-- decoded operation. A matching physical RTL retirement is a separate
-- obligation on the source of events.
structure Retires (alu : ALU) (program : Image) (m : Machine) (e : Event)
    (s t : State) : Prop where
  platform : Platform e s t (effect m e)
  recorded : commit (.Regidx e.rd) e.value t = .ok RETIRE_SUCCESS (install e.rd e.value t)
  decoded : (ext_decode e.insn >>= execute) s = .ok RETIRE_SUCCESS (install e.rd e.value t)
  product : withALU alu e (decode e.insn) s = .ok RETIRE_SUCCESS (install e.rd e.value t)
  executed : step program s = .ok () (nextState (install e.rd e.value t))
  after : StateOK (advance m e) (nextState (install e.rd e.value t))

theorem retireDecoded {alu : ALU} {program : Image}
    {m : Machine} {e : Event} {s t : State}
    (word : Decoded e.insn) (same : action e (decode e.insn) = withALU alu e (decode e.insn))
    (start : StateOK m s) (atPC : lookup program m.pc = some e.insn)
    (check : matchesEffect m e (effect m e) = true) (staged : Stage e s t (effect m e)) :
    Retires alu program m e s t := by
  obtain ⟨p, pres, profile, next⟩ := stage_ok start check staged
  have i : Inputs m e s := ⟨⟨read_reg start.pc, read_reg start.next, start.profile.cfi_idle _⟩,
    read_eq _ _ _ (start.regs _), read_eq _ _ _ (start.regs _)⟩
  have recorded := commit_eq e.rd e.value t
  have real := implements m e s t (decode e.insn) i p
  unfold effect at check
  rw [observed m e _ check, recorded] at real
  have decoded := word.exec (e := e) start.profile
  rw [real] at decoded
  have target := (install_next (s := t) e.rd e.value).trans next
  refine ⟨p, recorded, decoded, (same ▸ real), ?_, ?_⟩
  · unfold step get_arch_pc
    rw [bind_ok (read_reg start.pc), atPC]
    obtain ⟨inst, dec, exec⟩ := word s start.profile
    simp only [bind_ok dec, exec, dispatch, bind_ok real]
    exact advancePC_ok _ _ target
  · unfold nextState
    rw [target]
    exact prepared _ (profile.install _ _)
      (advance_registers _ _ _ (preserved _ _ _ start.regs pres))

theorem retire {alu : ALU} (ok : Correct alu) {program : Image} (image : DecodedImage program)
    {m : Machine} {e : Event} {s t : State}
    (start : StateOK m s) (atPC : lookup program m.pc = some e.insn)
    (check : matchesEffect m e (effect m e) = true) (staged : Stage e s t (effect m e)) :
    Retires alu program m e s t := by
  exact retireDecoded (image.get atPC) (replace_alu ok e _) start atPC check staged

def Execution (alu : ALU) (program : Image) (m : Machine) (s : State) :
    List Event → State → Prop
  | [], z => z = s
  | e :: es, z => ∃ t, Retires alu program m e s t ∧
      Execution alu program (advance m e) (nextState (install e.rd e.value t)) es z

theorem execute_trace {alu : ALU} (ok : Correct alu) {program : Image}
    (image : DecodedImage program) (es : List Event) (m : Machine) (s : State)
    (start : StateOK m s) (fetch : fetched program es = true) (check : checks m es = true)
    (mem : MemoryReady m s es) :
    ∃ z, Execution alu program m s es z ∧ run program es.length s = .ok () z ∧
      StateOK (es.foldl advance m) z := by
  induction es generalizing m s with
  | nil => exact ⟨s, rfl, rfl, start⟩
  | cons e es ih =>
    obtain ⟨matchE, rest⟩ := Bool.and_eq_true_iff.mp check
    simp only [fetched, List.all_cons, Bool.and_eq_true, beq_iff_eq] at fetch
    rw [pc_matches matchE] at fetch
    obtain ⟨t, staged, tail⟩ := mem
    have hd := retire ok image start fetch.1 matchE staged
    obtain ⟨z, history, ran, final⟩ := ih _ _ hd.after fetch.2 rest tail
    refine ⟨z, ⟨t, hd, history⟩, ?_, final⟩
    rw [List.length_cons, run, bind_ok hd.executed]
    exact ran

def ProgramRefines (alu : ALU) (program : Image) (rtl sail : List Event) :=
  Refines alu program rtl sail ∧ DecodedImage program ∧
    ∀ s, StateOK reset s → MemoryReady reset s rtl →
      ∃ z, Execution alu program reset s rtl z ∧ run program rtl.length s = .ok () z ∧
        StateOK (rtl.foldl advance reset) z

theorem program_refines {alu : ALU} (ok : Correct alu) {program : Image} {rtl sail : List Event}
    (image : DecodedImage program) (agree : Agreement rtl sail)
    (fetch : fetched program rtl = true) (check : checks reset rtl = true) :
    ProgramRefines alu program rtl sail :=
  ⟨refine ok agree fetch check, image,
    fun s start => execute_trace ok image rtl reset s start fetch check⟩

end SailBridge.Sequence

#print axioms SailBridge.Sequence.program_refines
