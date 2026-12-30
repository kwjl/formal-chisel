import RVWMOLitmus
import MemoryAddress

/-! Relate the *same* prefix of the global memory order to the generated
Sail LW/SW instructions. The register context belongs to the issuing
hart. Shared memory is computed from the entire preceding prefix. -/
noncomputable section
namespace SailBridge.Litmus
open RVWMO LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Memory Memory.Scalar
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def src (e : Op) : regidx := .Regidx (BitVec.ofNat 5 (baseReg e.addr.toNat))

-- The parser checks the last retired values of these registers on this
-- hart. Relating that register file to a Sail context is a separate premise.
structure Context (e : Op) (s : State) : Prop where
  profile : Sequence.Profile s
  status : s.regs.get? .mstatus = some 0
  base : rX_bits (src e) s = .ok e.addr s
  operand : e.store → rX_bits (.Regidx 11) s = .ok e.data s
  read : e.store = false → ∀ (v : BitVec (8*width e.size)) t,
    read_ram .Read_plain (.Physaddr e.addr) (width e.size) false s = .ok (v,()) t →
    vmem_read_addr (.Virtaddr e.addr) (width e.size) (.Load .Data) false false false s = .ok (.Ok v) t
  write : e.store → ∀ (v : BitVec (8*width e.size)) t,
    write_ram .Write_plain (.Physaddr e.addr) (width e.size) v () s = .ok true t →
    vmem_write_addr (.Virtaddr e.addr) (width e.size) v (.Store .Data) false false false s =
      .ok (.Ok true) t

theorem address {s e} (ctx : Context e s) (st : Bool) :
    get_transformed_data_addr (src e) (sign_extend (m := 64) 0#12) (kind st) (width e.size) s =
      .ok (.Ext_DataAddr_OK (.Virtaddr e.addr)) s := by
  simp only [get_transformed_data_addr,ext_data_get_addr,bind_assoc,Sequence.bind_ok ctx.base,
    pure_bind,Sequence.bind_ok (transform s ctx.profile ctx.status st _)]
  change EStateM.Result.ok (Ext_DataAddr_Check.Ext_DataAddr_OK (.Virtaddr (e.addr + 0#64))) s = _
  rw [BitVec.add_zero]

private theorem lifted {α β : Type} (a : SailM α) :
    ExceptT.run (liftM a : SailME β α) = (a >>= fun x => pure (Except.ok x)) := by rfl

def Instruction (e : Op) (s : State) : Prop :=
  if e.store then execute_STORE 0#12 (.Regidx 11) (src e) 4 s = .ok RETIRE_SUCCESS (advance s e)
  else execute_LOAD 0#12 (src e) (.Regidx 11) false 4 s = commit (.Regidx 11) e.data s

theorem instruction {s m e} (ctx : Context e s) (valid : word e = true)
    (ok : test m e = true) (h : agrees s m [e]) : Instruction e s := by
  simp only [word,Bool.and_eq_true,beq_iff_eq] at valid
  have len : 4 = width e.size := by rw [valid.1]; rfl
  unfold Instruction
  rw [len]
  cases op : e.store
  · have mem : ∀ i, i < width e.size → s.mem[e.addr.toNat + i]? = some (byte e.data i) := by
      intro i hi
      rw [bytes ok op i hi]
      exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    have flat := ctx.read op _ _ (ram s e.addr e.data e.size mem)
    have sum := address ctx false
    change get_transformed_data_addr _ _ (.Load .Data) _ _ = _ at sum
    have sign := valid.2
    simp only [op,Bool.false_or,beq_iff_eq] at sign
    have got : vmem_read (src e) (sign_extend (m := 64) 0#12) (width e.size)
        (.Load .Data) false false false s = .ok (.Ok (payload e.data e.size)) s := by
      simp only [vmem_read,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
        pure_bind,Sequence.bind_ok sum,ExceptT.run_pure,Sequence.bind_ok flat]
      rfl
    simp only [Bool.false_eq_true,if_false,load_ok _ _ _ _ _ _ _ _ got,← extension,sign]
  · have sum := address ctx true
    change get_transformed_data_addr _ _ (.Store .Data) _ _ = _ at sum
    have written := ctx.write op _ _ (Memory.Scalar.write s e.addr e.data e.size)
    simp only [if_true,advance,op]
    apply store_ok _ _ _ _ _ e.data _ _ _ true (ctx.operand op) rfl
    simp only [vmem_write,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,bind_assoc,lifted,
      pure_bind,Sequence.bind_ok sum,ExceptT.run_pure,Sequence.bind_ok written]
    rfl

def Actions (es : List Op) : Prop :=
  ∀ pre e post, es = pre ++ e :: post → ∀ initialState,
    let s := pre.foldl advance (seed initialState zero (footprint es))
    Context e s → Instruction e s

theorem actions {x} (ok : check x = true) : Actions (globalOrder x) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  intro pre e post cut s state ctx
  subst state
  have testAt := (atCut ok.1.2 cut).1
  have legal := ok.2 e (by rw [cut]; simp)
  apply instruction ctx legal testAt
  rw [cut]
  have start := initial s zero (pre ++ e :: post)
  have smaller : agrees (seed s zero (footprint (pre ++ e :: post))) zero (pre ++ [e]) := by
    intro a ha
    apply start
    simp only [footprint,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_append] at ha ⊢
    exact ha.imp_right Or.inl
  exact Buffer.project _ _ _ _ smaller

theorem execute {p0 p1 bus} (ok : audit p0 p1 bus = true) :
    ∀ x, collect p0 p1 bus = some x → Actions (globalOrder x) := by
  intro x hx
  unfold audit at ok
  rw [hx] at ok
  exact actions ok

end SailBridge.Litmus
