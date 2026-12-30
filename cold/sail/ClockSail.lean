import ClockFabric
import LastStore

/-! Compare dirty refills and writebacks to the Sail state obtained
by retiring the prefix before the transfer. A cold grant instead reads
the initialized backing image. The two cuts are different when a store
has already committed but still needs write permission. -/
namespace SailBridge.ClockFabric
open ClockReplay Sequence RVFI
open Memory Memory.Scalar

def key (b : Beat) (hi : Bool) : Key :=
  BitVec.ofNat 61 (b.addr / 8 + hi.toNat)

def half (b : Beat) (hi : Bool) : Word :=
  BitVec.ofNat 64 (b.value >>> (64 * hi.toNat))

def atReset (rev : History) (b : Beat) :=
  b.kind != .releaseData && (lastWrite rev b.addr).isNone

def front (rs : List Report) (rev : History) (b : Beat) :=
  if atReset rev b then [] else rs.takeWhile (fun r => r.cycle < b.time)

def retired (rs : List Report) (b : Beat) :=
  (rs.takeWhile (fun r => r.cycle < b.time)).map Report.event

def writtenBack (rs : List Report) (b : Beat) :=
  let m := (retired rs b).foldl advance reset
  m.mem (key b false) == half b false && m.mem (key b true) == half b true

def apart (b : Beat) (e : Event) : Bool :=
  decide (e.wmask = 0 ∨ (key b false ≠ index e.addr ∧ key b true ≠ index e.addr))

-- For a dirty return, inspect only the intervening store addresses.
-- No comparison of the grant or installation payload to Sail is made.
def gap (rs : List Report) (rev : History) (b : Beat) : Bool :=
  match lastWrite rev b.addr with
  | none => true
  | some w =>
    let old := retired rs w
    let now := retired rs b
    let tail := now.drop old.length
    decide (now = old ++ tail) && tail.all (apart b)

def validate (rs : List Report) (rev : History) (b : Beat) :=
  match b.kind with
  | .acquire => true
  | .releaseData => writtenBack rs b
  | .grant | .install => gap rs rev b

def inspect (rs : List Report) (rev : History) : History → Bool
  | [] => true
  | b::bs => validate rs rev b && inspect rs (b::rev) bs

def audit (boom : Bool) (pins : String) : Bool :=
  match observe boom pins, transfers boom pins with
  | some rs, some bs => checksFrom [] bs && inspect rs [] bs
  | _,_ => false

def Committed (rs : List Report) (rev : History) : Prop :=
  ∀ w ∈ rev, w.kind = .releaseData → writtenBack rs w = true

theorem past (rs : List Report) (pre : History) (b : Beat) (post rev : History)
    (h : inspect rs rev (pre ++ b::post) = true) (start : Committed rs rev) :
    Committed rs (pre.reverse ++ rev) ∧ validate rs (pre.reverse ++ rev) b = true := by
  induction pre generalizing rev with
  | nil => exact ⟨start,(Bool.and_eq_true_iff.mp h).1⟩
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc]
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp h
    refine ih _ later ?_
    intro w hw kind
    rcases List.mem_cons.mp hw with rfl | hw
    · simpa only [validate,kind] using now
    · exact start w hw kind

theorem stable (b : Beat) (es : List Event) (safe : es.all (apart b) = true)
    (m : Machine) (hi : Bool) :
    (es.foldl advance m).mem (key b hi) = m.mem (key b hi) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp safe
    rw [List.foldl_cons,ih later]
    have noWrite : e.wmask = 0 ∨ key b hi ≠ index e.addr := by
      rcases of_decide_eq_true now with zero | ⟨lo,up⟩
      · exact .inl zero
      · cases hi
        · exact .inr lo
        · exact .inr up
    simp only [advance, if_pos noWrite]

theorem payload (rs : List Report) (b : Beat) (h : writtenBack rs b = true) (hi : Bool) :
    ((retired rs b).foldl advance reset).mem (key b hi) = half b hi := by
  simp only [writtenBack,Bool.and_eq_true,beq_iff_eq] at h
  cases hi
  · exact h.1
  · exact h.2

theorem returned {rs : List Report} {b : Beat} {rev : History}
    (prev : Committed rs rev) (value : b.value = expected rev b.addr)
    (time : gap rs rev b = true) (kind : b.kind ≠ .releaseData) (hi : Bool) :
    (((front rs rev b).map Report.event).foldl advance reset).mem (key b hi) =
      half b hi := by
  unfold expected at value
  unfold gap at time
  cases found : lastWrite rev b.addr with
  | none =>
    simp only [found] at value
    simp [front,atReset,kind,found,half,value,reset]
  | some w =>
    simp only [found,Bool.and_eq_true,decide_eq_true_eq] at time
    simp only [found] at value
    have pair := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq] at pair
    have linked := prev w (List.mem_of_find?_eq_some found) pair.1
    have k : key b hi = key w hi := by simp only [key,pair.2]
    have v : half b hi = half w hi := by simp only [half,value]
    simp only [front,atReset,found,Option.isNone_some,Bool.and_false,Bool.false_eq_true,ite_false]
    change ((retired rs b).foldl advance reset).mem (key b hi) = _
    rw [time.1,List.foldl_append,stable _ _ time.2,k,v]
    exact payload rs w linked hi

theorem wordAt (rs : List Report) (pre : History) (b : Beat) (post : History)
    (control : checksFrom [] (pre ++ b::post) = true)
    (h : inspect rs [] (pre ++ b::post) = true) (data : b.kind ≠ .acquire) (hi : Bool) :
    (((front rs pre.reverse b).map Report.event).foldl advance reset).mem
      (key b hi) = half b hi := by
  have ok := atBeat _ _ _ _ control
  have all := past _ _ _ _ _ h (by simp [Committed])
  rw [List.append_nil] at ok all
  obtain ⟨prev,now⟩ := all
  cases kind : b.kind with
  | acquire => contradiction
  | releaseData =>
    simp only [validate,kind] at now
    simpa [front,atReset,kind,retired] using payload rs b now hi
  | grant =>
    obtain ⟨_,_,_,val⟩ := grantOrigin ok kind
    exact returned prev val (by simpa [validate,kind] using now) (by simp [kind]) hi
  | install =>
    obtain ⟨_,_,_,_,_,_,_,_,_,val⟩ := installOrigin ok kind
    exact returned prev val (by simpa [validate,kind] using now) (by simp [kind]) hi

theorem cut (rs : List Report) (rev : History) (b : Beat) :
    ∃ rest, rs.map Report.event = (front rs rev b).map Report.event ++ rest := by
  unfold front
  split
  · exact ⟨_,rfl⟩
  · refine ⟨(rs.dropWhile (fun r => r.cycle < b.time)).map Report.event,?_⟩
    rw [← List.map_append,List.takeWhile_append_dropWhile]

noncomputable section
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def keys (es : List Event) (bs : History) :=
  keysOf es ++ bs.map (fun b => key b false) ++ bs.map (fun b => key b true)

def Snapshot (alu : ALU) (prog : Image) (ks : List Key) (es : List Event) (b : Beat) :=
  ∀ s, StateOK reset s →
    let init := seed s reset ks
    routed prog init es →
    ∃ z, Execution alu prog reset init es z ∧ run prog es.length init = .ok () z ∧
      StateOK (es.foldl advance reset) z ∧
      ∀ hi, read_ram .Read_plain (.Physaddr (BitVec.ofNat 64 (baseOf (key b hi)))) 8 false z =
        .ok (half b hi,()) z

theorem physical (z : State) (m : Machine) (ks : List Key) (b : Beat)
    (matchBytes : Matches ks m z) (known : ∀ hi, key b hi ∈ ks)
    (value : ∀ hi, m.mem (key b hi) = half b hi) (hi : Bool) :
    read_ram .Read_plain (.Physaddr (BitVec.ofNat 64 (baseOf (key b hi)))) 8 false z =
      .ok (half b hi,()) z := by
  have small : baseOf (key b hi) < 2^64 := by
    unfold baseOf
    have := (key b hi).isLt
    omega
  apply read_word
  intro i bound
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,← value]
  exact matchBytes _ (known _) i bound

def Bytes (xs : List Event) (b : Beat) :=
  ∀ hi i, i < 8 → byte (half b hi) i = Scalar.latest xs (key b hi) i

-- Connect one captured sector to every later retirement reading a word
-- of that sector. Stores since the snapshot take priority, byte by byte.
def LaterLoads (es xs : List Event) (b : Beat) :=
  ∀ mid e post, es = xs ++ mid ++ e :: post → e.rmask ≠ 0 →
    ∀ hi, index e.addr = key b hi → ∀ i, i < width e.size →
      let lane := off e.addr + i
      byte e.rdata i =
        match lastStore mid (key b hi) lane with
        | some w => written w lane
        | none => byte (half b hi) lane

theorem laterLoads {es xs : List Event} {b : Beat}
    (valid : checks reset es = true) (data : Bytes xs b) : LaterLoads es xs b := by
  intro mid e post eq active hi addr i lim lane
  subst es
  have one := (Bool.and_eq_true_iff.mp (Scalar.suffix _ _ _ valid)).1
  have bound := fits e.addr e.size (firstRead active one).1
  have small : lane < 8 := by unfold lane; omega
  have val := newest valid active i lim
  rw [val,addr,data hi lane small]
  unfold Scalar.latest lastStore
  rw [List.reverse_append,List.find?_append]
  cases mid.reverse.find? (covers (key b hi) lane) <;> rfl

def Refills (boom : Bool) (pins : String) (alu : ALU) (prog : Image) (es : List Event) :=
  ∃ rs bs, observe boom pins = some rs ∧ rs.map Report.event = es ∧
    transfers boom pins = some bs ∧ checksFrom [] bs = true ∧
    ∀ pre b post, bs = pre ++ b::post →
      (b.kind = .install → Origin pre.reverse b) ∧
      (b.kind ≠ .acquire →
        let xs := (front rs pre.reverse b).map Report.event
        (∃ rest, es = xs ++ rest) ∧
        Bytes xs b ∧ LaterLoads es xs b ∧
        Snapshot alu prog (keys es bs) xs b)

theorem refines {boom : Bool} {pins : String} {alu : ALU} {prog : Image} {es : List Event}
    (unit : Correct alu) (image : DecodedImage prog) (sample : replay boom pins = some es)
    (fetch : fetched prog es = true) (ok : checks reset es = true) (safe : audit boom pins = true) :
    Refills boom pins alu prog es := by
  unfold replay at sample
  unfold audit at safe
  cases obs : observe boom pins with
  | none => rw [obs] at sample; contradiction
  | some rs =>
    rw [obs] at sample safe
    change some (rs.map Report.event) = some es at sample
    have ev := Option.some.inj sample
    cases parsed : transfers boom pins with
    | none => rw [parsed] at safe; contradiction
    | some bs =>
      rw [parsed] at safe
      obtain ⟨valid,words⟩ := Bool.and_eq_true_iff.mp safe
      refine ⟨rs,bs,obs,ev,parsed,valid,?_⟩
      intro pre b post e
      subst bs
      constructor
      · apply installOrigin
        simpa using atBeat _ _ _ _ valid
      intro data xs
      obtain ⟨rest,eq⟩ := cut rs pre.reverse b
      have split : es = xs ++ rest := ev.symm.trans eq
      have good : checks reset xs = true := checked_prefix _ _ _ (split ▸ ok : checks reset (xs ++ rest) = true)
      have bytes : Bytes xs b := by
        intro hi i bound
        rw [← wordAt _ _ _ _ valid words data hi]
        change byte ((xs.foldl advance reset).mem (key b hi)) i = _
        rw [lastLane _ _ _ bound _ good]
        unfold Scalar.latest
        cases lastStore xs (key b hi) i with
        | some _ => rfl
        | none => simp [byte,reset]
      refine ⟨⟨_,split⟩,bytes,laterLoads ok bytes,?_⟩
      intro s st init route
      let ks := keys es (pre ++ b::post)
      have known : ∀ x ∈ xs, index x.addr ∈ ks := by
        intro x hx
        apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_map_of_mem
        rw [split]
        exact List.mem_append_left _ hx
      have tracked : ∀ hi, key b hi ∈ ks := by
        have here : b ∈ pre ++ b::post := List.mem_append_right _ (.head _)
        intro hi
        cases hi
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem here))
        · exact List.mem_append_right _ (List.mem_map_of_mem here)
      rw [split] at fetch ok
      simp only [fetched,List.all_append,Bool.and_eq_true] at fetch
      have start := initial ks s reset st
      obtain ⟨z,execution,ran,after,mem⟩ := execute unit image start.1 start.2 known
        fetch.1 (checked_prefix _ _ _ ok) route
      refine ⟨z,execution,ran,after,physical z _ ks b mem tracked ?_⟩
      intro hi
      exact wordAt _ _ _ _ valid words data hi

end
end SailBridge.ClockFabric
