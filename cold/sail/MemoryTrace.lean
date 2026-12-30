import MemHW
import InFlight
import MemoryImage
import MemoryAddress

/-! A retirement projection with delayed stores and outstanding loads.
Instruction, address and data generation for aligned SD and LD use the
per-core translated datapaths. The environment chooses when and at what
address to sample memory, and which physical tag to consume or cancel. -/
noncomputable section
namespace SailBridge.InFlight
open Sequence RVFI LeanRV64D
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

-- A load uses the buffered response directly. No guard involves the
-- expected data. The outstanding entry must still name the selected word.
inductive Emit (boom : Bool) (u : Core) : Event → Prop
  | load (w : BitVec 32) (tag : Tag) (data : Data)
      (enc : w &&& 0x707f = 0x3003)
      (low : MemHW.baseVal (view u) w < 0x4000000000)
      (fits : MemHW.loadAddr (view u) w < 0x4000000000)
      (align : (MemHW.loadAddr (view u) w).extractLsb' 0 3 = 0)
      (ready : u.known (index (MemHW.loadAddr (view u) w)))
      (tagged : u.table tag = some (index (MemHW.loadAddr (view u) w),data)) :
      Emit boom u (MemHW.loadEventFrom boom (view u) u.count w data)
  | store (w : BitVec 32) (enc : w &&& 0x707f = 0x3023)
      (low : MemHW.baseVal (view u) w < 0x4000000000)
      (fits : MemHW.storeAddr (view u) w < 0x4000000000)
      (align : (MemHW.storeAddr (view u) w).extractLsb' 0 3 = 0) :
      Emit boom u (MemHW.storeEvent boom (view u) u.count w)
  | other (e : Event) (order : e.order = u.count)
      (plain : NoMemory (view u) e)
      (checked : matchesEffect (view u) e (effect (view u) e) = true) : Emit boom u e

-- This contract on the Sail platform concerns translation and faults.
-- The memory map, read value and effect on other addresses are derived.
def Flat (m : Machine) (s : State) (e : Event) :=
  match effect m e with
  | .load a _ => s.regs.get? .mstatus = some 0 ∧ Memory.AddrRead s a
  | .store a _ => s.regs.get? .mstatus = some 0 ∧ Memory.AddrWrite s a
  | _ => True

def Initialized (u : Core) (s : State) := ∀ k, u.known k → Memory.Initialized s k

theorem output {boom : Bool} {u : Core} {e : Event} (h : Emit boom u e) (v : valid u) :
    e.order = u.count ∧ matchesEffect (view u) e (effect (view u) e) = true ∧
    ∀ s, StateOK (view u) s → Initialized u s → Flat (view u) s e → Memory.Access (view u) s e := by
  cases h with
  | load w tag data enc low fits align ready tagged =>
    have correct : data = (view u).mem (index (MemHW.loadAddr (view u) w)) := v tag _ _ tagged
    rw [correct]
    have form := MemHW.loadForm boom (view u) u.count w ((view u).mem (index (MemHW.loadAddr (view u) w))) enc low fits align
    refine ⟨?_, MemHW.load boom (view u) u.count w enc low fits align, ?_⟩
    · rw [form]
    intro s state init flat
    have sz : w.extractLsb' 12 2 = 3 := by bv_decide -structures -enums
    simp only [form,Flat,Memory.Access,effect,MemHW.decodeLoad w enc,predict] at flat ⊢
    exact ⟨sz, init _ ready, Memory.flatRead s (view u) state flat.1 _ flat.2⟩
  | store w enc low fits align =>
    have form := MemHW.storeForm boom (view u) u.count w enc low fits align
    refine ⟨?_, MemHW.store boom (view u) u.count w enc low fits align, ?_⟩
    · rw [form]
    intro s state _ flat
    have sz : w.extractLsb' 12 2 = 3 := by bv_decide -structures -enums
    simp only [form,Flat,Memory.Access,effect,MemHW.decodeStore w enc,predict] at flat ⊢
    exact ⟨sz,Memory.flatWrite s (view u) state flat.1 _ flat.2⟩
  | other e order plain checked =>
    refine ⟨order,checked,?_⟩
    intro s _ _ _
    unfold NoMemory at plain
    unfold Memory.Access
    generalize effect (view u) e = a at *
    cases a <;> first | contradiction | trivial

-- Every list position represents one retirement, irrespective of
-- intervening silent steps. The two cores may have different schedules.
inductive Path (boom : Bool) (prog : Image) : Core → List Event → Core → Prop
  | stop (u) : Path boom prog u [] u
  | idle {u v z es} : Quiet u v → Path boom prog v es z → Path boom prog u es z
  | event {u e z es} : Emit boom u e → lookup prog u.pc = some e.insn →
      Path boom prog (after u e) es z → Path boom prog u (e :: es) z

-- Require the flat mapping only at the actual reference state for a
-- reached prefix. This does not require an expected run or a target state.
def mapped (prog : Image) (m : Machine) (s : State) : List Event → Prop
  | [] => True
  | e :: es => Flat m s e ∧ ∀ t, step prog s = .ok () t → mapped prog (advance m e) t es

theorem simulate {boom : Bool} {prog : Image} {alu : ALU} (unit : Correct alu)
    (dec : DecodedImage prog) {u v : Core} {es : List Event} (p : Path boom prog u es v)
    {s : State} (init : StateOK (view u) s) (ram : Memory.Coherent (view u) s)
    (known : Initialized u s) (tags : valid u) (flat : mapped prog (view u) s es) :
    valid v ∧ es.map Event.order = List.range' u.count es.length ∧
    v.count = u.count + es.length ∧
    ∃ z, run prog es.length s = .ok () z ∧ Execution alu prog (view u) s es z ∧
      StateOK (view v) z ∧ Memory.Coherent (view v) z ∧ Initialized v z := by
  induction p generalizing s with
  | stop => exact ⟨tags,rfl,rfl,s,rfl,rfl,init,ram,known⟩
  | @idle u x z es h _ ih =>
    obtain ⟨same,live,keys,orders⟩ := quiet tags h
    have old : Initialized x s := by unfold Initialized; rw [keys]; exact known
    rw [← same] at init ram flat
    have out := ih init ram old live flat
    rw [same,orders] at out
    exact out
  | @event u e v es h word _ ih =>
    obtain ⟨order,legal,access⟩ := output h tags
    rw [mapped] at flat
    obtain ⟨t,staged,coherent,keep,wrote⟩ := Memory.preserve init ram legal (access s init known flat.1)
    have hd := Sequence.retire unit dec init word legal staged
    have keys : Initialized (after u e) (nextState (install e.rd e.value t)) := by
      intro k member
      rcases member with old|⟨we,rfl⟩
      · exact keep _ (known _ old)
      · exact wrote we
    have hdOK := hd.after
    have tail := flat.2 _ hd.executed
    rw [← projected] at hdOK coherent tail
    obtain ⟨live,ranks,count,z,ran,exec,last,bytes,cover⟩ :=
      ih hdOK coherent keys (preserved u e tags) tail
    refine ⟨live,?_,?_,z,?_,?_,last,bytes,cover⟩
    · rw [List.map_cons,order,ranks,List.length_cons,List.range'_succ]; rfl
    · rw [count,List.length_cons]
      change u.count + 1 + es.length = _
      omega
    · rw [List.length_cons,run,bind_ok hd.executed]
      exact ran
    · rw [projected] at exec
      exact ⟨t,hd,exec⟩

-- The two traces share only the image, starting machine and number
-- of retirements. In particular the addresses sampled speculatively,
-- pending stores, response tags and RAM drain order may differ.
theorem agree {prog : Image} {a b : ALU} (left : Correct a) (right : Correct b)
    (dec : DecodedImage prog) (m : Machine) (s : State) (ok : StateOK m s)
    (keys : List Key) {boom rocket : Core} {xs ys : List Event}
    (bs : Path true prog (start m (· ∈ keys)) xs boom)
    (rs : Path false prog (start m (· ∈ keys)) ys rocket)
    (bp : mapped prog m (Memory.seed s m keys) xs)
    (rp : mapped prog m (Memory.seed s m keys) ys)
    (same : boom.count = rocket.count) :
    boom.pc = rocket.pc ∧ (∀ r, boom.regs r = rocket.regs r) ∧
    ∀ k, boom.known k ∨ rocket.known k →
      StoreBuffer.read boom.q k = StoreBuffer.read rocket.q k := by
  obtain ⟨init,ram,full⟩ := Memory.seed_ok s m keys ok
  obtain ⟨_,_,lc,z,r1,_,st,bytes,seen⟩ :=
    simulate left dec bs init ram full (initial m _) bp
  obtain ⟨_,_,rc,t,r2,_,st',bytes',seen'⟩ :=
    simulate right dec rs init ram full (initial m _) rp
  have len : xs.length = ys.length := by
    rw [lc,rc] at same
    exact Nat.add_left_cancel same
  rw [len] at r1
  have eq : z = t := by
    have h := r1.symm.trans r2
    cases h
    rfl
  subst t
  refine ⟨Option.some.inj (st.pc.symm.trans st'.pc),?_,?_⟩
  · intro r; exact Option.some.inj ((st.regs r).symm.trans (st'.regs r))
  · intro k h
    exact Memory.agree bytes bytes' k (h.elim (seen k) (seen' k))

end SailBridge.InFlight
