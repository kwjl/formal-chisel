import ByteMerge
import MemoryAddress
import ClockReplay

/-! From a checked clock log to generated Sail execution. The external
platform contract specifies address routing, never the returned data or
the memory contents after a store. -/
noncomputable section
namespace SailBridge.Memory.Scalar
open RVFI Sequence LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def route (s : State) (e : Event) : Prop :=
  let n := width e.size
  match decode e.insn with
  | .ld => s.regs.get? .mstatus = some 0 ∧
    ∀ (v : BitVec (8*n)) t, read_ram .Read_plain (.Physaddr e.addr) n false s = .ok (v,()) t →
      vmem_read_addr (.Virtaddr e.addr) n (.Load .Data) false false false s = .ok (.Ok v) t
  | .st => s.regs.get? .mstatus = some 0 ∧
    ∀ (v : BitVec (8*n)) t, write_ram .Write_plain (.Physaddr e.addr) n v () s = .ok true t →
      vmem_write_addr (.Virtaddr e.addr) n v (.Store .Data) false false false s = .ok (.Ok true) t
  | _ => True

def routed (prog : Image) (s : State) : List Event → Prop
  | [] => True
  | e :: es => route s e ∧ ∀ z, Sequence.step prog s = .ok () z → routed prog z es

theorem address {s : State} {m : Machine} (ok : StateOK m s)
    (status : s.regs.get? .mstatus = some 0) (st : Bool) (e : Event) (imm : BitVec 12)
    (addr : e.addr = x m e + imm.signExtend 64) :
    get_transformed_data_addr (base e) (sign_extend (m := 64) imm) (kind st) (width e.size) s =
      .ok (.Ext_DataAddr_OK (.Virtaddr e.addr)) s := by
  have r : rX_bits (base e) s = .ok (x m e) s := read_eq _ _ _ (ok.regs _)
  simp only [get_transformed_data_addr,ext_data_get_addr,bind_assoc,bind_ok r,pure_bind,
    bind_ok (transform s ok.profile status st _),addr]
  rfl

private theorem lifted {α β : Type} (a : SailM α) :
    ExceptT.run (liftM a : SailME β α) = (a >>= fun x => pure (Except.ok x)) := by rfl

theorem stage {keys : List Key} {s : State} {m : Machine} {e : Event}
    (ok : StateOK m s) (mem : Matches keys m s) (member : index e.addr ∈ keys)
    (legal : matchesEffect m e (effect m e) = true) (flat : route s e) :
    ∃ t, Stage e s t (effect m e) ∧
      Matches keys (advance m e) (nextState (install e.rd e.value t)) := by
  have keep (t : State) (same : t.mem = s.mem) (zero : e.wmask = 0) :
      Matches keys (advance m e) (nextState (install e.rd e.value t)) := by
    intro k key i hi
    have eq : (nextState (install e.rd e.value t)).mem = s.mem := by
      unfold install; split <;> exact same
    simp only [eq,advance,zero,true_or,if_true]
    exact mem k key i hi
  generalize ef : effect m e = op at legal ⊢
  cases op
  case load a d =>
    have ld : decode e.insn = .ld := by
      unfold effect at ef
      cases h : decode e.insn <;> rw [h] at ef <;> simp only [predict] at ef
      case bne => split at ef <;> contradiction
      all_goals first | rfl | contradiction
    have pair := Bool.and_eq_true_iff.mp legal
    have eq : e.addr = a := congrArg Event.addr (of_decide_eq_true pair.2)
    have zero : e.wmask = 0 := congrArg Event.wmask (of_decide_eq_true pair.2)
    subst a
    simp only [effect,ld,predict,Effect.load.injEq] at ef
    simp only [route,ld] at flat
    have addr := address ok flat.1 false e (immediate e) ef.1.symm
    change get_transformed_data_addr _ _ (.Load .Data) _ _ = _ at addr
    have phys := load mem e.addr e.size member pair.1
    rw [← ef.1,ef.2,ef.1] at phys
    have virt := flat.2 _ _ phys
    refine ⟨s,⟨?_,fun _ => rfl,ok.profile,rfl⟩,keep s rfl zero⟩
    simp only [Platform,read,vmem_read,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,
      bind_assoc,lifted,pure_bind,bind_ok addr,ExceptT.run_pure,bind_ok virt]
    rfl
  case store a d =>
    have st : decode e.insn = .st := by
      unfold effect at ef
      cases h : decode e.insn <;> rw [h] at ef <;> simp only [predict] at ef
      case bne => split at ef <;> contradiction
      all_goals first | rfl | contradiction
    have pair := Bool.and_eq_true_iff.mp legal
    have eq : e.addr = a := congrArg Event.addr (of_decide_eq_true pair.2)
    have data : e.wdata = RVFI.extend d e.size true := congrArg Event.wdata (of_decide_eq_true pair.2)
    have mask : e.wmask = bytes e.size := congrArg Event.wmask (of_decide_eq_true pair.2)
    have nz : e.wmask ≠ 0 := by rw [mask]; generalize e.size = n; rcases sizes n with rfl|rfl|rfl|rfl <;> decide
    subst a
    simp only [effect,st,predict,Effect.store.injEq] at ef
    simp only [route,st] at flat
    have addr := address ok flat.1 true e (storeImm e) ef.1.symm
    change get_transformed_data_addr _ _ (.Store .Data) _ _ = _ at addr
    let t := putN s e.addr.toNat (payload d e.size) (width e.size)
    have virt := flat.2 _ _ (write s e.addr d e.size)
    have sr : t.regs = s.regs := regs ..
    have frame : MemoryFrame s t := by
      refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
      · intro k; unfold readX; rw [sr]
      · rw [sr]; exact ok.profile.machine
      · rw [sr]; exact ok.profile.cfg
      · rw [sr]; exact ok.profile.compressed
      · rw [sr]
    refine ⟨t,⟨?_,frame⟩,?_⟩
    · simp only [Platform,vmem_write,SailME.run,PreSail.PreSailME.run,ExceptT.run_bind,
        bind_assoc,lifted,pure_bind,bind_ok addr,ExceptT.run_pure,bind_ok virt]
      rfl
    · have post := store mem e e.addr d rfl nz data pair.1
      intro k h i hi
      unfold install
      split <;> exact post k h i hi
  case jump target =>
    have zero : e.wmask = 0 := congrArg Event.wmask (of_decide_eq_true (Bool.and_eq_true_iff.mp legal).2)
    exact ⟨{s with regs := s.regs.insert .nextPC target},rfl,keep _ rfl zero⟩
  case bad => contradiction
  all_goals exact ⟨s,rfl,keep s rfl (congrArg Event.wmask (of_decide_eq_true legal))⟩


theorem execute {alu : ALU} (unit : Correct alu) {prog : Image} (image : DecodedImage prog)
    {keys : List Key} {es : List Event} {s : State} {m : Machine}
    (st : StateOK m s) (ram : Matches keys m s) (known : ∀ e ∈ es, index e.addr ∈ keys)
    (fetch : fetched prog es = true) (check : checks m es = true) (mapping : routed prog s es) :
    ∃ z, Execution alu prog m s es z ∧ run prog es.length s = .ok () z ∧
      StateOK (es.foldl advance m) z ∧ Matches keys (es.foldl advance m) z := by
  induction es generalizing m s with
  | nil => exact ⟨s,rfl,rfl,st,ram⟩
  | cons e es ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp check
    simp only [fetched,List.all_cons,Bool.and_eq_true,beq_iff_eq] at fetch
    rw [pc_matches valid] at fetch
    rw [routed] at mapping
    obtain ⟨t,event,bytes⟩ := stage st ram (known e (.head _)) valid mapping.1
    have hd := retire unit image st fetch.1 valid event
    obtain ⟨z,exec,ran,final,last⟩ := ih hd.after bytes (fun x h => known x (.tail _ h))
      fetch.2 rest (mapping.2 _ hd.executed)
    refine ⟨z,⟨t,hd,exec⟩,?_,final,last⟩
    rw [List.length_cons,run,bind_ok hd.executed]
    exact ran

def keysOf (es : List Event) := es.map (fun e => index e.addr)

-- An arbitrary retirement boundary, including a cut inside a multi-lane
-- clock. Require successful routing only through that boundary.
def Prefixes (alu : ALU) (prog : Image) (es : List Event) :=
  ∀ (front back : List Event), es = front ++ back →
    ∀ s, StateOK reset s →
    let keys := keysOf es
    let start := seed s reset keys
    routed prog start front →
    ∃ z, Execution alu prog reset start front z ∧ run prog front.length start = .ok () z ∧
      StateOK (front.foldl advance reset) z ∧ Matches keys (front.foldl advance reset) z

theorem checked_prefix (m : Machine) (front back : List Event)
    (h : checks m (front ++ back) = true) : checks m front = true := by
  induction front generalizing m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨x,ih _ y⟩

theorem prefixes {alu : ALU} {prog : Image} {es : List Event}
    (unit : Correct alu) (image : DecodedImage prog)
    (fetch : fetched prog es = true) (check : checks reset es = true) :
    Prefixes alu prog es := by
  intro front back append s ok keys start mapping
  have init := initial keys s reset ok
  have known : ∀ e ∈ front, index e.addr ∈ keys := by
    intro e h
    apply List.mem_map_of_mem
    rw [append]
    exact List.mem_append_left _ h
  rw [append] at fetch check
  simp only [fetched,List.all_append,Bool.and_eq_true] at fetch
  exact execute unit image init.1 init.2 known fetch.1 (checked_prefix _ _ _ check) mapping

def Refines (boom : Bool) (pins : String) (alu : ALU) (prog : Image) (sail : List Event) :=
  ∃ es, ClockReplay.replay boom pins = some es ∧ Agreement es sail ∧ Prefixes alu prog es

theorem certify {boom : Bool} {pins : String} {alu : ALU} {prog : Image} {es sail : List Event}
    (unit : Correct alu) (image : DecodedImage prog) (sample : ClockReplay.replay boom pins = some es)
    (agree : Agreement es sail) (fetch : fetched prog es = true) (check : checks reset es = true) :
    Refines boom pins alu prog sail :=
  ⟨es,sample,agree,prefixes unit image fetch check⟩

end SailBridge.Memory.Scalar
