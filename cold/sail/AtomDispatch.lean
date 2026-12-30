import AtomRAM
import AtomTrace
import SailAtomDecode

/-! Dispatch the recorded atomic and scalar instruction bits at every
cut of one verified permutation. The global proof needs no Sail
reservation oracle. Instruction dispatch uses an explicit per-cut port. -/
noncomputable section
namespace SailBridge.AtomTrace
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Memory Memory.Scalar
open AtomOrder SailAtom
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev x5 := regidx.Regidx 5
abbrev x6 := regidx.Regidx 6
abbrev x11 := regidx.Regidx 11
abbrev x12 := regidx.Regidx 12
def baseOfLoad (e : Event) := if e.addr == primary then x5 else x6

def Inputs (e : Event) (s : State) (win : Bool) : Prop :=
  match e.kind with
  | .amo _ => Enabled s ∧ ∃ pb,
      AMOPort s x5 x11 x12 e.addr e.operand e.size .AMOADD false false pb
  | .lr => Enabled s ∧ LRPort s x5 e.addr e.size false false
  | .sc => Enabled s ∧ SCPort s x5 x11 e.addr e.operand e.size false false win
  | .load => Base s (baseOfLoad e) e.addr ∧ AddrRead s e.addr
  | .store => Base s x6 e.addr ∧ AddrWrite s e.addr ∧ rX_bits x11 s = .ok e.operand s

def result (e : Event) (s : State) :=
  if e.kind == .store then (pure RETIRE_SUCCESS : SailM ExecutionResult) s
  else commit x12 e.result s

theorem ldWord {s : State} (p : Sequence.Profile s) (e : Event) :
    (ext_decode (if e.addr == primary then 0x0002b603 else 0x00033603) >>= execute) s =
      execute_LOAD 0#12 (baseOfLoad e) x12 false 8 s := by
  unfold baseOfLoad
  split
  · have dec : Sequence.Decoded 0x0002b603 := by sail_decode
    exact dec.exec (e := Sequence.stub 0x0002b603) p
  · have dec : Sequence.Decoded 0x00033603 := by sail_decode
    exact dec.exec (e := Sequence.stub 0x00033603) p

theorem sdWord {s : State} (p : Sequence.Profile s) :
    (ext_decode 0x00b33023 >>= execute) s = execute_STORE 0#12 x11 x6 8 s := by
  have dec : Sequence.Decoded 0x00b33023 := by sail_decode
  exact dec.exec (e := Sequence.stub 0x00b33023) p

theorem ld {s rs a d} (port : Base s rs a) (route : AddrRead s a)
    (read : read_ram .Read_plain (.Physaddr a) 8 false s = .ok (payload d 3,()) s) :
    execute_LOAD 0#12 rs x12 false 8 s = commit x12 d s := by
  have sum := SailAtom.address port (.Load .Data) 8
  have flat := route _ _ read
  have get : vmem_read rs (sign_extend (m := 64) 0#12) (width 3)
      (.Load .Data) false false false s = .ok (.Ok (payload d 3)) s := by
    change vmem_read rs (zeros (n := 64)) 8 (.Load .Data) false false false s = _
    simp only [vmem_read,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,
      SailAtom.lifted,pure_bind,Sequence.bind_ok sum,ExceptT.run_pure,Sequence.bind_ok flat]
    rfl
  change execute_LOAD _ _ _ _ (width 3) _ = _
  rw [load_ok _ _ _ _ _ _ _ _ get,← extension]
  rfl

theorem sd {s a d t} (port : Base s x6 a) (route : AddrWrite s a)
    (input : rX_bits x11 s = .ok d s)
    (write : write_ram .Write_plain (.Physaddr a) 8 (payload d 3) () s = .ok true t) :
    execute_STORE 0#12 x11 x6 8 s = .ok RETIRE_SUCCESS t := by
  have sum := SailAtom.address port (.Store .Data) 8
  have flat := route _ _ write
  apply store_ok 0#12 x6 x11 3 _ d _ _ _ true input rfl
  change vmem_write x6 (zeros (n := 64)) 8 _ (.Store .Data) false false false s = _
  simp only [vmem_write,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,
    SailAtom.lifted,pure_bind,Sequence.bind_ok sum,ExceptT.run_pure,Sequence.bind_ok flat]
  rfl

def Actions (es : List Event) :=
  ∀ pre e post, es = pre ++ e :: post → ∀ s,
    let before := state zero es pre s
    Inputs e before (held e pre.reverse) →
    (ext_decode (insn e) >>= execute) before = result e (state zero es (pre ++ [e]) s)

theorem dispatch {es} (h : verify es = true) : Actions es := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at h
  have ok := h.1.1.1
  intro pre e post step s before ctx
  have shape := h.2 e (by rw [step]; simp)
  have size := beq_iff_eq.mp shape.1
  subst before
  unfold Inputs at ctx
  unfold insn result
  cases k : e.kind <;> rw [k] at ctx <;> simp only [beq_self_eq_true,if_true]
  case amo f =>
    have eq : f = 0 := by simpa [k] using shape.2
    subst f
    obtain ⟨en,pb,port⟩ := ctx
    have act := AtomOrder.amo ok step k s (rs1 := x5) (rs2 := x11) (rd := x12)
      (aq := false) (rl := false) (pb := pb) port
    rw [size] at act
    rw [addD port.profile en]
    exact act
  case lr =>
    have act := AtomOrder.lr ok step k s (rd := x12) ctx.2
    rw [size] at act
    rw [lrD ctx.2.profile ctx.1]
    exact act
  case sc =>
    have act := AtomOrder.sc ok step k s (rd := x12) (status h.1.1.2 step k) ctx.2
    rw [size] at act
    rw [scD ctx.2.profile ctx.1]
    exact act
  case load =>
    have read := AtomOrder.shared ok step (by simp [reads,k]) (shared ok step) s
    rw [size] at read
    rw [ldWord ctx.1.profile e,ld ctx.1 ctx.2 read,following]
    simp [RVWMO.advance,effect,writes,k]
  case store =>
    have wr := writeValue e (by simp [writes,k]) (state zero es pre s)
    simp only [value,k] at wr
    rw [size] at wr
    rw [sdWord ctx.1.profile,sd ctx.1 ctx.2.1 ctx.2.2 wr,following]
    rfl

end SailBridge.AtomTrace
