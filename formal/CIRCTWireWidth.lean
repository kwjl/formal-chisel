import CIRCTNext

/- Recover wire ranges from the kernel-checked topology and op widths.
   The caller supplies only the primary input and current state valuation.
   No range or control information from generated C++ is used. -/
namespace CIRCTSSA.Private.Row
open Design Next Ports FabricReset.Cert
set_option maxHeartbeats 9000000

private theorem shifted {x bits n w : Nat} (h : x < 2 ^ bits) (fit : bits + n ≤ w) :
    x * 2 ^ n < 2 ^ w :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos n))
    (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) fit)

private theorem inject_bound {x bits n y w : Nat} (hx : x < 2 ^ w)
    (hy : y < 2 ^ bits) (pos : 0 < bits) (rows : w % bits = 0) :
    Memory.inject w bits x n y < 2 ^ w := by
  unfold Memory.inject
  split
  · next inside =>
    have eq : w / bits * bits = w := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero rows)
    have count : n < w / bits := (Nat.mul_lt_mul_right pos).mp (by rwa [eq])
    have top := Nat.mul_le_mul_right bits count
    rw [Nat.succ_mul, eq, Nat.add_comm] at top
    exact Nat.xor_lt_two_pow hx (shifted
      (Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) hy) top)
  · exact hx

def before (width : Nat → Nat) (i j : Nat) := bif Nat.ble (Nat.add j 1) i then width j else 0

private theorem signed (x y n : Nat) (v : Bool) : signedLT x y n v < 2 ^ 1 := by
  delta signedLT
  simp only
  split <;> exact Bool.toNat_lt _

theorem denotes (w v : Array Nat) (width : Nat → Nat) (i : Nat) (o : Node)
    (ok : validOp width i (encode o) = true)
    (args : ∀ j n, before width i j = n → 0 < n → v[j]! < 2^n)
    (sizes : ∀ j, 0 < before width i j → w[j]! = before width i j) :
    denote w v o < 2 ^ o.width := by
  obtain ⟨k, b, a, c, e⟩ := o
  unfold before at *
  cases k <;>
    simp only [encode, code, validOp, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, denote] at ok ⊢
  · have hi : a + 1 ≤ 1 <<< b := ok.2
    rw [Nat.shiftLeft_eq, Nat.one_mul] at hi
    exact hi
  · exact Nat.and_lt_two_pow _ (args c b ok.2.2 ok.1)
  · exact Nat.or_lt_two_pow (args a b ok.2.1 ok.1) (args c b ok.2.2 ok.1)
  · exact Nat.xor_lt_two_pow (args a b ok.2.1 ok.1) (args c b ok.2.2 ok.1)
  · exact Nat.mod_lt _ (Nat.two_pow_pos b)
  · have := args a b ok.2.1 ok.1
    split <;> omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos b)
  · split
    · exact Nat.mod_lt _ (Nat.two_pow_pos b)
    · exact Nat.two_pow_pos b
  · split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (args a b ok.2.1 ok.1)
    · exact Nat.two_pow_pos b
  · have h := Nat.lt_of_le_of_lt (Nat.div_le_self v[a]! (2 ^ min b v[c]!)) (args a b ok.2.1 ok.1)
    split
    · exact Nat.or_lt_two_pow h (Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    · exact h
  · obtain ⟨_, ⟨⟨⟨x,y⟩,sz⟩,lo⟩⟩ := ok
    rw [Nat.add_eq, lo] at sz
    rw [lo] at y
    exact Nat.or_lt_two_pow (shifted (args a _ rfl x) (Nat.le_of_eq sz))
      (Nat.lt_of_lt_of_le (args c e lo y) (Nat.pow_le_pow_right (by decide) (by omega)))
  · split
    · exact args e b ok.2.2 ok.1
    · exact args c b ok.2.1.2 ok.1
  · exact Nat.mod_lt _ (Nat.two_pow_pos b)
  · have h := args a c ok.2.1.1 ok.2.1.2
    have le := Nat.mul_le_mul_right ((2^b-1)/(2^c-1)) (show v[a]! ≤ 2^c-1 by omega)
    exact Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.mul_div_le _ _)) (Nat.sub_lt (Nat.two_pow_pos b) (by decide : 0 < 1))
  all_goals try rw [ok.2.2]; exact Bool.toNat_lt _
  all_goals try
    rw [ok.2.2]
    exact signed _ _ _ _
  · rw [ok.2.2]; unfold parity
    exact Nat.mod_lt _ (by decide)
  · split
    · exact Nat.mod_lt _ (Nat.two_pow_pos b)
    · exact Nat.two_pow_pos b
  · rw [sizes e ok.2.1.2]
    exact inject_bound (args a b ok.2.1.1.1 ok.1) (args e _ rfl ok.2.1.2) ok.2.1.2 ok.2.2
  · exact args a b ok.2 ok.1
  · exact Nat.two_pow_pos b

def values (d : Design) (f : Nat → Nat) := wires d (regs d f) (pins d f)

theorem wire {d : Design} (f : Nat → Nat) (i : Nat) (lo : d.base ≤ i) (hi : i < d.limit) :
    (values d f)[i]! = denote d.graph.widths ((values d f).extract 0 i) (d.named.node i) :=
  wire_eq (by delta Ports.regs; simp [start, Design.base]) (by delta pins; simp [start, Design.base]) _ lo hi

theorem first {d : Design} (f : Nat → Nat) (i : Nat) (lo : i < d.base) :
    (values d f)[i]! = (BitVec.ofNat (d.named.width i) (f i)).toNat := by
  have joined : pins d f ++ regs d f = start d f := by
    delta pins Ports.regs
    rw [Array.extract_append_extract]
    simp [Design.base, start]
  rw [values, Next.initial (by delta Ports.regs; simp [start, Design.base])
      (by delta pins; simp [start, Design.base]) _ lo, joined]
  simp [start, getElem!_def, Array.getElem?_ofFn, lo]

private theorem before_eq (width : Nat → Nat) (i j : Nat) :
    before width i j = if j < i then width j else 0 := by
  unfold before
  by_cases h : j < i
  · rw [if_pos h, Nat.ble_eq.mpr (show Nat.add j 1 ≤ i from h), cond_true]
  · rw [if_neg h, show Nat.ble (Nat.add j 1) i = false from Bool.eq_false_iff.mpr
      (fun eq => h (Nat.ble_eq.mp eq)), cond_false]

theorem bounded {d : Design} (ok : d.Checked) (f : Nat → Nat) (i : Nat) (hi : i < d.limit) :
    (values d f)[i]! < 2 ^ d.named.width i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases low : i < d.base
    · rw [first f _ low]; exact BitVec.isLt _
    have ge := Nat.le_of_not_lt low
    have t := ok.steps _ ge hi
    simp only [checkOp, matchesAt, Bool.and_eq_true, beq_iff_eq] at t
    have eq : encode (d.named.node i) = d.target.op i := by
      generalize encode (d.named.node i) = a, d.target.op i = b at *
      cases a
      cases b
      simp_all
    have valid : validOp d.named.width i (encode (d.named.node i)) = true := by
      rw [eq, show d.named.width = d.target.width by simp [Table.width, ok.widths]]
      exact t.1.2
    rw [wire _ i ge hi]
    change _ < 2 ^ (d.named.node i).width
    apply denotes _ _ _ _ _ valid
    · intro k n eq pos
      by_cases earlier : k < i
      · have sz : d.named.width k = n := by simpa [before_eq, earlier] using eq
        rw [prior _ earlier, ← sz]
        exact ih k earlier (Nat.lt_trans earlier hi)
      · simp [before_eq, earlier] at eq
        omega
    · intro k pos
      by_cases earlier : k < i
      · simpa [before_eq, earlier] using Ports.width d k _ (Nat.lt_trans earlier hi) rfl
      · simp [before_eq, earlier] at pos

end CIRCTSSA.Private.Row
