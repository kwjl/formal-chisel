import AtomDispatch

/-! Quantified conclusions of an accepted two-hart history, in addition
to the program-specific coverage check in AtomTrace.verify. -/
namespace SailBridge.AtomTrace
open AtomOrder Memory RVWMO
set_option maxRecDepth 12000

structure Witness (es : List Event) : Prop where
  workload : data es = expected
  order : ∀ pre e post, es = pre ++ e :: post →
    ∀ f ∈ post, e.hart = f.hart → e.rank < f.rank
  value : ∀ pre e post, es = pre ++ e :: post → reads e = true →
    ∀ i, i < width e.size → Candidate zero (pre.map effect) (sample e) (post.map effect)
      (e.addr.toNat + i) (byte e.result i)
  reservation : ∀ pre e post, es = pre ++ e :: post → e.kind = .sc →
    e.result = if held e pre.reverse then 0 else 1
  atomic : ∀ pre e post, es = pre ++ e :: post → success e = true →
    ∃ a r mid, Pair zero pre e a r mid
  failed : ∀ pre e post, es = pre ++ e :: post → e.kind = .sc → e.result ≠ 0#64 →
    ∀ s, state zero es (pre ++ [e]) s = state zero es pre s
  dispatch : Actions es

theorem witness {es} (h : verify es = true) : Witness es := by
  have full := dispatch h
  simp only [verify,Bool.and_eq_true] at h
  have ok := h.1.1.1
  refine ⟨of_decide_eq_true h.1.2,fun _ _ _ splitAt _ mem => strict ok splitAt mem,
    fun _ _ _ splitAt => AtomOrder.loadValue ok splitAt,
    fun _ _ _ splitAt => status h.1.1.2 splitAt,
    fun _ _ _ splitAt => atomicity ok splitAt,?_,full⟩
  intro pre e post splitAt sc failed s
  rw [following]
  simp [advance,AtomOrder.effect,writes,sc,failed]

def Refines (image : Sequence.Image) (p q : String) :=
  ∃ events, collect image p q = some events ∧
    (global events).Perm events ∧ Witness (global events)

theorem sound {image p q} (h : audit image p q = true) : Refines image p q := by
  unfold audit at h
  split at h
  next events gathered => exact ⟨events,gathered,List.mergeSort_perm _ _,witness h⟩
  next => contradiction

-- Check a counterfactual *without* testing the final load, the expected
-- sequence or the original SC result. End immediately after changing
-- the failed SC to success. There can be no valid LR for this attempt.
def pretend : List Event → List Event
  | [] => []
  | e :: post =>
    if e.kind == .sc && e.operand == 9 then [{e with result := 0}] else e :: pretend post

def conflict (image : Sequence.Image) (p q : String) :=
  match collect image p q with
  | none => false
  | some es => !AtomOrder.check Event.rank zero (pretend (global es))

end SailBridge.AtomTrace
