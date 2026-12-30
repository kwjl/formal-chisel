import RVWMO

/-! Execute the witnessed order against one shared physical Sail RAM.
Only touched locations are initialized. Each read is compared with
the observed payload at exactly its own width. -/
noncomputable section
namespace SailBridge.RVWMO
open Memory Memory.Scalar LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def area (e : Op) := (List.range (width e.size)).map (fun i => e.addr.toNat + i)
def footprint (xs : List Op) := xs.flatMap area

def seed (s : State) (m : RAM) (xs : List Nat) : State :=
  {s with mem := xs.foldr (fun x acc => acc.insert x (m x)) s.mem}

def agrees (s : State) (m : RAM) (xs : List Op) :=
  ∀ x ∈ footprint xs, s.mem[x]? = some (m x)

theorem initial (s : State) (m : RAM) (es : List Op) :
    agrees (seed s m (footprint es)) m es := by
  intro x hx
  unfold seed
  generalize footprint es = ys at *
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons,Std.ExtHashMap.getElem?_insert]
    by_cases same : y = x
    · subst y; simp
    simp only [beq_iff_eq,if_neg same]
    exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm same))

def advance (s : State) (e : Op) :=
  if e.store then putN s e.addr.toNat (payload e.data e.size) (width e.size) else s

theorem step {s m e es} (h : agrees s m (e :: es)) :
    agrees (advance s e) (update m e) es := by
  intro x hx
  have old := h x (List.mem_append_right _ hx)
  cases op : e.store <;> simp [op,advance,update,covers,octet,contents,old]
  split <;> rfl

def action (e : Op) : SailM Bool := do
  if e.store then
    write_ram .Write_plain (.Physaddr e.addr) (width e.size) (payload e.data e.size) ()
  else
    let (v,_) ← read_ram .Read_plain (.Physaddr e.addr) (width e.size) false
    pure (v == payload e.data e.size)

theorem effect {s m e es} (h : agrees s m (e :: es)) (ok : test m e = true) :
    action e s = .ok true (advance s e) := by
  cases op : e.store
  · have mem : ∀ i, i < width e.size → s.mem[e.addr.toNat + i]? = some (byte e.data i) := by
      intro i hi
      rw [bytes ok op i hi]
      exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    simp only [action,op,Bool.false_eq_true,if_false,advance]
    rw [Sequence.bind_ok (ram s e.addr e.data e.size mem)]
    simp only [beq_self_eq_true]
    rfl
  · simp only [action,op,if_true,advance]
    exact Memory.Scalar.write _ _ _ _

def execute : List Op → SailM Bool
  | [] => pure true
  | e :: es => do
    if ← action e then execute es else pure false

theorem simulate {s m es} (h : agrees s m es) (ok : accept m es = true) :
    execute es s = .ok true (es.foldl advance s) := by
  induction es generalizing s m with
  | nil => rfl
  | cons e es ih =>
    simp only [accept,Bool.and_eq_true] at ok
    rw [execute,Sequence.bind_ok (effect h ok.1.1)]
    exact ih (step h) ok.2

-- Every earlier-in-program-order pair, hence every possible preserved
-- program order subrelation, is oriented consistently. The list itself
-- is finite, and the event type has no LR/SC pairs.
structure Witness (m : RAM) (es : List Op) : Prop where
  order : es.Pairwise (fun a b => a.hart = b.hart → a.rank < b.rank)
  scalar : ∀ pre e post, es = pre ++ e :: post → Sequence.aligned e.addr e.size = true
  reads : ∀ pre e post, es = pre ++ e :: post → e.store = false →
    ∀ i, i < width e.size → Candidate m pre e post (e.addr.toNat + i) (byte e.data i)
  sail : ∀ s, let t := seed s m (footprint es)
    execute es t = .ok true (es.foldl advance t)

theorem certify {m es} (ok : accept m es = true) : Witness m es :=
  ⟨ordered ok, fun _ _ _ h => (Bool.and_eq_true_iff.mp (atCut ok h).1).1,
    fun _ _ _ h => loadValue ok h,fun s => simulate (initial s m es) ok⟩

end SailBridge.RVWMO
