import ScalarExecution

/-! Independently replayed schedules on the same immutable image. A common
retirement cut can be inside a packet. The two clocks, total lengths and
simulator traces need not be equal. -/
noncomputable section
namespace SailBridge.Paired
open RVFI Sequence Memory Memory.Scalar LeanRV64D
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem prediction (m : Machine) {a b : Event} (eq : a.insn = b.insn) :
    effect m a = effect m b := by
  unfold effect
  rw [eq]
  cases decode b.insn <;>
    simp only [predict,x,y,immediate,storeImm,upper,shift,branch,Event.size,eq]

-- The observable fields are uniquely determined by the decoded effect.
-- In particular no load data or effective address agreement is assumed.
theorem unique (m : Machine) (p : Image) (n : Nat) {a b : Event}
    (x : a.check n = true) (y : b.check n = true)
    (left : lookup p a.pc = some a.insn) (right : lookup p b.pc = some b.insn)
    (ha : matchesEffect m a (effect m a) = true)
    (hb : matchesEffect m b (effect m b) = true) : a = b := by
  rw [pc_matches ha] at left
  rw [pc_matches hb] at right
  have code := Option.some.inj (left.symm.trans right)
  have rank : a.order = b.order := by
    simp only [Event.check,Bool.and_eq_true,beq_iff_eq] at x y
    exact x.1.1.1.trans y.1.1.1.symm
  rw [prediction m code] at ha
  cases h : effect m b <;> simp only [h,matchesEffect,Bool.and_eq_true,decide_eq_true_eq,
    Bool.false_eq_true,Event.size,Event.unsigned,rank,code] at ha hb
  all_goals first | exact ha.trans hb.symm | exact ha.2.trans hb.2.symm

theorem common (p : Image) (m : Machine) (n : Nat) (xs ys : List Event)
    (xo : ordered n xs = true) (yo : ordered n ys = true)
    (xf : fetched p xs = true) (yf : fetched p ys = true)
    (xc : checks m xs = true) (yc : checks m ys = true)
    (k : Nat) (a : k ≤ xs.length) (b : k ≤ ys.length) :
    xs.take k = ys.take k := by
  induction k generalizing xs ys n m with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at a
    | cons x xs =>
      cases ys with
      | nil => simp at b
      | cons y ys =>
        simp only [ordered,checks,Bool.and_eq_true] at xo yo xc yc
        simp only [fetched,List.all_cons,Bool.and_eq_true,beq_iff_eq] at xf yf
        have eq := unique m p n xo.1 yo.1 xf.1 yf.1 xc.1 yc.1
        subst y
        rw [List.take_succ_cons,List.take_succ_cons]
        apply congrArg (List.cons x)
        exact ih _ _ _ _ xo.2 yo.2 xf.2 yf.2 xc.2 yc.2
          (Nat.le_of_succ_le_succ a) (Nat.le_of_succ_le_succ b)

def Together (p : Image) (boom rocket : ALU) (bp rp : String) :=
  ∃ xs ys, ClockReplay.replay true bp = some xs ∧ ClockReplay.replay false rp = some ys ∧
    ∀ k, k ≤ xs.length → k ≤ ys.length →
      xs.take k = ys.take k ∧
      ∀ s, StateOK reset s →
        let keys := keysOf xs ++ keysOf ys
        let start := seed s reset keys
        routed p start (xs.take k) →
        ∃ z, run p k start = .ok () z ∧
          Execution boom p reset start (xs.take k) z ∧
          Execution rocket p reset start (ys.take k) z ∧
          StateOK ((xs.take k).foldl advance reset) z ∧
          Matches keys ((ys.take k).foldl advance reset) z

theorem schedules {p : Image} {boom rocket : ALU} {bp rp : String} {xs ys : List Event}
    (img : DecodedImage p) (bu : Correct boom) (ru : Correct rocket)
    (bx : ClockReplay.replay true bp = some xs) (ry : ClockReplay.replay false rp = some ys)
    (xo : ordered 0 xs = true) (yo : ordered 0 ys = true)
    (xf : fetched p xs = true) (yf : fetched p ys = true)
    (xc : checks reset xs = true) (yc : checks reset ys = true) :
    Together p boom rocket bp rp := by
  refine ⟨xs,ys,bx,ry,?_⟩
  intro k a b
  have same := common p reset 0 xs ys xo yo xf yf xc yc k a b
  refine ⟨same,?_⟩
  intro s st keys start mapping
  have init := initial keys s reset st
  have known : ∀ e ∈ xs.take k, index e.addr ∈ keys := by
    intro e he
    apply List.mem_append_left
    exact List.mem_map_of_mem (List.mem_of_mem_take he)
  have fetch : fetched p (xs.take k) = true := by
    rw [← List.take_append_drop k xs] at xf
    simp only [fetched,List.all_append,Bool.and_eq_true] at xf
    exact xf.1
  have good : checks reset (xs.take k) = true :=
    checked_prefix _ _ (xs.drop k) (by rw [List.take_append_drop]; exact xc)
  obtain ⟨z,boomRun,done,profile,ram⟩ := execute bu img init.1 init.2 known fetch good mapping
  obtain ⟨w,rocketRun,other,_⟩ := execute ru img init.1 init.2 known fetch good mapping
  rw [done] at other
  cases other
  rw [List.length_take,Nat.min_eq_left a] at done
  rw [← same]
  exact ⟨_,done,boomRun,rocketRun,profile,ram⟩

end SailBridge.Paired
