import ScalarExecution

/-! An architectural last-writer law for the observed load bytes.
Each lane searches the preceding retirements independently, so a result
can include bytes from several overlapping stores. No routing premise
or assumed value for a virtual load is needed for this part. -/
noncomputable section
namespace SailBridge.Memory.Scalar
open RVFI Sequence ClockReplay
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def covers (k : Key) (i : Nat) (e : Event) : Bool :=
  decide (e.wmask ≠ 0 ∧ k = index e.addr ∧ off e.addr ≤ i ∧ i < off e.addr + width e.size)

def written (e : Event) (i : Nat) : Byte :=
  (payload e.wdata e.size).extractLsb' (8*(i-off e.addr)) 8

def lastStore (es : List Event) (k : Key) (i : Nat) :=
  es.reverse.find? (covers k i)

def latest (es : List Event) (k : Key) (i : Nat) : Byte :=
  match lastStore es k i with
  | some e => written e i
  | none => 0

private theorem canonical (m : Machine) (e : Event) (nz : e.wmask ≠ 0)
    (ok : matchesEffect m e (effect m e) = true) : extend e.wdata e.size true = e.wdata := by
  cases eq : effect m e <;> rw [eq] at ok
  case bad => contradiction
  case reg =>
    exact False.elim (nz (congrArg Event.wmask (of_decide_eq_true ok)))
  case skip =>
    exact False.elim (nz (congrArg Event.wmask (of_decide_eq_true ok)))
  case store a d =>
    have same : e.wdata = extend d e.size true :=
      congrArg Event.wdata (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)
    rw [same]
    unfold extend
    bv_decide -structures -enums
  all_goals exact False.elim (nz (congrArg Event.wmask
    (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)))

theorem cell (m : Machine) (e : Event) (k : Key) (i : Nat) (hi : i < 8)
    (ok : matchesEffect m e (effect m e) = true) :
    byte ((advance m e).mem k) i =
      if covers k i e then written e i else byte (m.mem k) i := by
  by_cases zero : e.wmask = 0
  · simp [covers,advance,zero]
  change e.wmask ≠ 0#8 at zero
  by_cases same : k = index e.addr
  · subst k
    have word : (advance m e).mem (index e.addr) =
        merge (m.mem (index e.addr)) e.wdata e.addr e.size := by
      simp [advance,zero,merge,canonical m e zero ok]
    rw [word,merged _ _ _ _ _ hi]
    simp [covers,zero,written]
  · rw [untouched m e _ same]
    simp [covers,same]

theorem lastLane (es : List Event) (k : Key) (i : Nat) (hi : i < 8)
    (m : Machine) (ok : checks m es = true) :
    byte ((es.foldl advance m).mem k) i =
      match lastStore es k i with
      | some e => written e i
      | none => byte (m.mem k) i := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.foldl_cons,ih _ later]
    unfold lastStore
    rw [List.reverse_cons,List.find?_append]
    cases es.reverse.find? (covers k i) with
    | some _ => rfl
    | none =>
      simp only [Option.or, List.find?_cons, List.find?_nil, cell m e k i hi now]
      cases covers k i e <;> rfl

theorem firstRead {m : Machine} {e : Event} (live : e.rmask ≠ 0)
    (ok : matchesEffect m e (effect m e) = true) :
    aligned e.addr e.size = true ∧
    e.rdata = extend (m.mem (index e.addr) >>> lane e.addr) e.size true := by
  cases eq : effect m e <;> rw [eq] at ok
  case bad => contradiction
  case reg => exact False.elim (live (congrArg Event.rmask (of_decide_eq_true ok)))
  case skip => exact False.elim (live (congrArg Event.rmask (of_decide_eq_true ok)))
  case load a d =>
    obtain ⟨al,value⟩ := Bool.and_eq_true_iff.mp ok
    have addr : e.addr = a := congrArg Event.addr (of_decide_eq_true value)
    have data : e.rdata = d := congrArg Event.rdata (of_decide_eq_true value)
    have ld : decode e.insn = .ld := by
      unfold effect at eq
      cases h : decode e.insn <;> rw [h] at eq <;> simp only [predict] at eq
      case bne => split at eq <;> contradiction
      all_goals first | rfl | contradiction
    simp only [effect,ld,predict,Effect.load.injEq] at eq
    rw [addr,data,← eq.1,← eq.2]
    exact ⟨by rw [eq.1]; exact al,rfl⟩
  all_goals exact False.elim (live (congrArg Event.rmask
    (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)))

theorem suffix (pre : List Event) (m : Machine) (es : List Event)
    (h : checks m (pre ++ es) = true) : checks (pre.foldl advance m) es = true := by
  induction pre generalizing m with
  | nil => exact h
  | cons e rest ih => exact ih _ (Bool.and_eq_true_iff.mp h).2

-- No bound on the trace length, the number of intervening writes to
-- other addresses or the number of different writers of a word.
theorem newest {pre post : List Event} {e : Event}
    (h : checks reset (pre ++ e :: post) = true) (active : e.rmask ≠ 0)
    (i : Nat) (hi : i < width e.size) :
    byte e.rdata i = latest pre (index e.addr) (off e.addr + i) := by
  have valid := (Bool.and_eq_true_iff.mp (suffix _ _ _ h)).1
  obtain ⟨al,data⟩ := firstRead active valid
  have lim := fits e.addr e.size al
  have small : off e.addr + i < 8 := by omega
  rw [data, shifted _ _ _ i hi al, lastLane _ _ _ small _ (checked_prefix _ _ _ h)]
  unfold latest
  cases lastStore pre (index e.addr) (off e.addr + i) with
  | some _ => rfl
  | none => simp [byte,reset]

end SailBridge.Memory.Scalar

namespace SailBridge.Memory.Scalar
open RVFI ClockReplay

-- The event has a traceable integer return, including the complete
-- queue index on BOOM. The returned *input* predates writeback there.
def linked (boom : Bool) (r : Report) : Bool :=
  match r.receipt with
  | none => r.event.rmask == 0
  | some t =>
    let e := r.event
    e.rmask != 0 && t.input.value == e.value.toNat &&
    e.rdata == extend (BitVec.ofNat 64 t.input.value) e.size true &&
    (if boom then
      t.input.source != .rocket && t.input.ptr % 32 < 24 && t.cycle + 2 < r.cycle
     else
      t.input.source == .rocket && t.input.ptr == 2 * e.rd.toNat && t.cycle == r.cycle)

def linkedAll (boom : Bool) (pins : String) : Bool :=
  match observe boom pins with
  | some rs => rs.all (linked boom)
  | none => false

noncomputable section
open Sequence

def FreshLoads (boom : Bool) (pins : String) (es : List Event) :=
  ∃ rs, observe boom pins = some rs ∧ rs.map Report.event = es ∧
    ∀ pre r post, rs = pre ++ r::post → r.event.rmask ≠ 0 →
      ∃ t, r.receipt = some t ∧ linked boom r = true ∧
        ∀ i, i < width r.event.size →
          byte (extend (BitVec.ofNat 64 t.input.value) r.event.size true) i =
            latest (pre.map Report.event) (index r.event.addr) (off r.event.addr + i)

theorem freshLoads {boom : Bool} {pins : String} {es : List Event}
    (sample : replay boom pins = some es) (ok : checks reset es = true)
    (links : linkedAll boom pins = true) : FreshLoads boom pins es := by
  unfold replay at sample
  cases h : observe boom pins with
  | none => rw [h] at sample; contradiction
  | some rs =>
    rw [h] at sample
    change some (rs.map Report.event) = some es at sample
    have ev := Option.some.inj sample
    simp only [linkedAll,h,List.all_eq_true] at links
    refine ⟨rs,h,ev,?_⟩
    intro pre r post eq active
    have link := links r (by rw [eq]; exact List.mem_append_right _ (.head _))
    have accepted := link
    rw [← ev,eq,List.map_append,List.map_cons] at ok
    unfold linked at link
    cases src : r.receipt with
    | none =>
      simp [src] at link
      exact False.elim (active link)
    | some t =>
      rw [src] at link
      have value := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link).1).2
      have eqData := beq_iff_eq.mp value
      refine ⟨t,rfl,accepted,?_⟩
      intro i hi
      rw [← eqData]
      exact newest ok active i hi

end
end SailBridge.Memory.Scalar

noncomputable section
namespace SailBridge.Memory.Scalar
open RVFI ClockReplay Sequence LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

-- Stop Sail immediately *before* a load. The only routing premises
-- concern earlier instructions. The plain read at this state returns
-- exactly the low bytes of the observed producer, without changing RAM.
def Readback (boom : Bool) (pins : String) (alu : ALU) (prog : Image) (es : List Event) :=
  ∃ rs, observe boom pins = some rs ∧ rs.map Report.event = es ∧
    ∀ pre r post, rs = pre ++ r::post → r.event.rmask ≠ 0 →
      ∃ t, r.receipt = some t ∧ linked boom r = true ∧
        let front := pre.map Report.event
        let e := r.event
        let v := extend (BitVec.ofNat 64 t.input.value) e.size true
        (∀ i, i < width e.size → byte v i = latest front (index e.addr) (off e.addr + i)) ∧
        ∀ s, StateOK reset s →
          let start := seed s reset (keysOf es)
          routed prog start front →
          ∃ z, Execution alu prog reset start front z ∧
            run prog front.length start = .ok () z ∧ StateOK (front.foldl advance reset) z ∧
            read_ram .Read_plain (.Physaddr e.addr) (width e.size) false z = .ok (payload v e.size,()) z

theorem readback {boom : Bool} {pins : String} {alu : ALU} {prog : Image} {es : List Event}
    (unit : Correct alu) (image : DecodedImage prog) (sample : replay boom pins = some es)
    (fetch : fetched prog es = true) (ok : checks reset es = true) (links : linkedAll boom pins = true) :
    Readback boom pins alu prog es := by
  obtain ⟨rs,obs,ev,fresh⟩ := freshLoads sample ok links
  refine ⟨rs,obs,ev,?_⟩
  intro pre r post eq active
  obtain ⟨t,src,accepted,bytes⟩ := fresh pre r post eq active
  refine ⟨t,src,accepted,bytes,?_⟩
  intro s state start routeOK
  have append : es = pre.map Report.event ++ r.event :: post.map Report.event := by
    rw [← ev,eq,List.map_append,List.map_cons]
  obtain ⟨z,exec,ran,after,matched⟩ := prefixes unit image fetch ok _ _ append s state routeOK
  have known : index r.event.addr ∈ keysOf es := by
    apply List.mem_map_of_mem
    rw [append]
    exact List.mem_append_right _ (.head _)
  rw [append] at ok
  have al := (firstRead active (Bool.and_eq_true_iff.mp (suffix _ _ _ ok)).1).1
  have lim := fits _ _ al
  refine ⟨z,exec,ran,after,ram _ _ _ _ ?_⟩
  intro i hi
  have bound : off r.event.addr + i < 8 := by omega
  rw [split r.event.addr,Nat.add_assoc,matched _ known _ bound,bytes _ hi,
      lastLane _ _ _ bound _ (checked_prefix _ _ _ ok)]
  unfold latest
  cases lastStore (pre.map Report.event) (index r.event.addr) (off r.event.addr + i) with
  | some _ => rfl
  | none => simp [byte,reset]

end SailBridge.Memory.Scalar
