import ByteRAM

/-! A physical byte belongs either to the new payload or to the previous
word. In particular a partial store cannot clobber its neighboring lanes. -/
noncomputable section
namespace SailBridge.Memory.Scalar
open RVFI Sequence LeanRV64D LeanRV64D.Functions
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def merge (v d a : Word) (n : Size) :=
  (v &&& ~~~(RVFI.extend (-1) n true <<< lane a)) ||| (RVFI.extend d n true <<< lane a)

def pick {w : Nat} (d : BitVec w) (i : BitVec 3) := (d >>> (i ++ 0#3)).extractLsb' 0 8

theorem pick_byte {w} (d : BitVec w) (i : Nat) (hi : i < 8) :
    d.extractLsb' (8 * i) 8 = pick d (BitVec.ofNat 3 i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def span (n : Size) : BitVec 4 := 1#4 <<< n

theorem span_ok (n : Size) : (span n).toNat = width n := by
  rcases sizes n with rfl|rfl|rfl|rfl <;> rfl

theorem selects (a : Word) (n : Size) (i : Nat) (hi : i < 8) :
    let j := BitVec.ofNat 3 i
    let b := a.extractLsb' 0 3
    (off a ≤ i ∧ i < off a + width n) ↔ (b ≤ j ∧ (j-b).zeroExtend 4 < span n) := by
  intro j b
  have val : j.toNat = i := by simp [j,Nat.mod_eq_of_lt hi]
  have small := b.isLt
  change (b.toNat ≤ i ∧ i < b.toNat + width n) ↔ _
  rw [← span_ok]
  simp only [BitVec.le_def,BitVec.lt_def,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_sub,val]
  omega

theorem merged (v d a : Word) (n : Size) (i : Nat) (hi : i < 8) :
    byte (merge v d a n) i = if off a ≤ i ∧ i < off a + width n then
      (payload d n).extractLsb' (8*(i-off a)) 8 else byte v i := by
  let b := a.extractLsb' 0 3
  let j := BitVec.ofNat 3 i
  have pin : pick (merge v d a n) j =
      if b ≤ j ∧ (j-b).zeroExtend 4 < span n then pick (payload d n) (j-b) else pick v j := by
    rcases sizes n with rfl|rfl|rfl|rfl <;>
      simp [pick,merge,span,lane,b,payload,width,RVFI.extend,Word] at * <;> bv_decide -enums -structures
  unfold byte
  rw [pick_byte _ _ hi,pin]
  split
  · rename_i yes
    have h := (selects a n i hi).mpr yes
    rw [if_pos h,pick_byte _ _ (by omega)]
    have idx : BitVec.ofNat 3 (i-off a) = j-b := by
      have base : BitVec.ofNat 3 (off a) = b := by apply BitVec.eq_of_toNat_eq; simp [off,b]
      exact (BitVec.ofNat_sub_ofNat_of_le i (off a) (by exact (a.extractLsb' 0 3).isLt) h.1).symm.trans (by rw [base])
    rw [idx]
  · rename_i no
    rw [if_neg (fun h => no ((selects a n i hi).mp h)),pick_byte _ _ hi]

theorem shifted (v a : Word) (n : Size) (i : Nat) (hi : i < width n)
    (align : aligned a n = true) :
    byte (RVFI.extend (v >>> lane a) n true) i = byte v (off a + i) := by
  have lim := fits a n align
  have h : off a + i < 8 := by omega
  have js : (BitVec.ofNat 3 i).zeroExtend 4 < span n := by
    rw [BitVec.lt_def,span_ok]
    simp [Nat.mod_eq_of_lt (show i < 8 by omega)]
    omega
  have sum : BitVec.ofNat 3 (off a + i) = a.extractLsb' 0 3 + BitVec.ofNat 3 i := by
    rw [BitVec.ofNat_add]
    have base : BitVec.ofNat 3 (off a) = a.extractLsb' 0 3 := by
      apply BitVec.eq_of_toNat_eq; simp [off]
    rw [base]
  unfold byte
  rw [pick_byte _ _ (by omega), pick_byte _ _ h,sum]
  clear sum
  simp only [pick,lane,span,aligned,RVFI.extend,Word,Size] at *
  bv_decide -enums -structures


def Matches (keys : List Key) (m : Machine) (s : State) :=
  ∀ k ∈ keys, ∀ i : Nat, i < 8 → s.mem[baseOf k + i]? = some (byte (m.mem k) i)

theorem initial (keys : List Key) (s : State) (m : Machine) (ok : StateOK m s) :
    StateOK m (seed s m keys) ∧ Matches keys m (seed s m keys) := by
  obtain ⟨st,coherent,ready⟩ := seed_ok s m keys ok
  refine ⟨st,?_⟩
  intro k member i hi
  obtain ⟨v,h⟩ := ready k member i hi
  rw [h,coherent k i hi v h]

theorem load {keys : List Key} {s : State} {m : Machine} (ok : Matches keys m s)
    (a : Word) (n : Size) (mem : index a ∈ keys) (align : aligned a n = true) :
    read_ram .Read_plain (.Physaddr a) (width n) false s =
      .ok (payload (RVFI.extend (m.mem (index a) >>> lane a) n true) n,()) s := by
  apply ram
  intro i hi
  rw [shifted _ _ _ _ hi align,split, Nat.add_assoc]
  exact ok _ mem _ (by have := fits a n align; omega)

theorem store {keys : List Key} {s : State} {m : Machine} (ok : Matches keys m s)
    (e : Event) (a d : Word) (addr : e.addr = a) (nz : e.wmask ≠ 0)
    (data : e.wdata = RVFI.extend d e.size true) (align : aligned a e.size = true) :
    Matches keys (advance m e) (putN s a.toNat (payload d e.size) (width e.size)) := by
  intro k mem i hi
  rw [contents,split]
  have lim := fits a e.size align
  by_cases same : k = index a
  · subst k
    have mergedWord : (advance m e).mem (index a) = merge (m.mem (index a)) d a e.size := by
      simp only [advance,addr,data,nz,ne_eq,not_true_eq_false,or_self,if_false,merge]
    rw [mergedWord,merged _ _ _ _ i hi]
    have here : (baseOf (index a) + off a ≤ baseOf (index a) + i ∧
        baseOf (index a) + i < baseOf (index a) + off a + width e.size) ↔
        (off a ≤ i ∧ i < off a + width e.size) := by omega
    simp only [here,Nat.add_sub_add_left,ok (index a) mem i hi]
    split <;> rfl
  · have ne := separated k (index a) same i hi
    rw [if_neg (by omega),untouched m e _ (by rw [addr]; exact same)]
    exact ok _ mem i hi

end SailBridge.Memory.Scalar
