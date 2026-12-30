import Execution

/-! Retired stores may drain out of order. A read overlays every pending
write on the backing word, resolving overlaps in program order. -/
noncomputable section
namespace SailBridge.StoreBuffer
open Sequence RVFI
abbrev Key := BitVec 61
abbrev Word := BitVec 64
abbrev Ram := Key → Word

structure Write where
  key : Key
  mask : Word
  data : Word

def pack (e : Event) : Write :=
  ⟨index e.addr, RVFI.extend (-1) e.size true <<< lane e.addr, e.wdata <<< lane e.addr⟩

def put (w : Write) (ram : Ram) (k : Key) : Word :=
  if k ≠ w.key then ram k else (ram k &&& ~~~w.mask) ||| w.data

-- Conservatively include the data bits in the footprint. Commutativity
-- does not rely on a separate well-formedness assumption for high bits.
def independent (x y : Write) :=
  x.key ≠ y.key ∨ (x.mask ||| x.data) &&& (y.mask ||| y.data) = 0

theorem commute (x y : Write) (ram : Ram) (apart : independent x y) :
    put x (put y ram) = put y (put x ram) := by
  funext k
  by_cases hx : k = x.key
  · by_cases hy : k = y.key
    · have bits := apart.resolve_left (fun ne => ne (hx.symm.trans hy))
      simp only [put,if_neg (fun (ne : k ≠ x.key) => ne hx),if_neg (fun (ne : k ≠ y.key) => ne hy)]
      change (x.mask ||| x.data) &&& (y.mask ||| y.data) = (0#64) at bits
      simp only [Word,Key] at *
      bv_decide -structures -enums
    · simp [put,hx,show x.key ≠ y.key by simpa [hx] using hy]
  · simp only [put,if_pos hx]

-- The newest write is at the head. The forwarder reads a single
-- address. Equal-address writes replace only their own lanes.
def forward : List Write → Ram → Ram
  | [], r => r
  | x :: xs, r => put x (forward xs r)

structure Queue where
  backing : Ram
  pending : List Write

def read (q : Queue) := forward q.pending q.backing
def retire (q : Queue) (e : Event) : Queue :=
  if e.wmask = 0 then q else {q with pending := pack e :: q.pending}

theorem commit (m : Machine) (q : Queue) (e : Event) (agrees : read q = m.mem) :
    read (retire q e) = (advance m e).mem := by
  funext k
  by_cases empty : e.wmask = 0
  · simp only [retire,empty,if_true,agrees,advance,true_or]
  · rw [retire,if_neg empty]
    change put (pack e) (read q) k = _
    rw [agrees]
    simp only [put,pack,advance,empty,false_or]

-- An enabled drain may remove an interior entry. Every older write
-- touching any of the same bits must have drained already.
inductive Drain : Queue → Queue → Prop
  | pick (ram : Ram) (before after : List Write) (x : Write)
      (clear : ∀ y ∈ after, independent x y) :
      Drain ⟨ram, before ++ x :: after⟩ ⟨put x ram, before ++ after⟩

theorem bypass (ram : Ram) (x : Write) (older : List Write)
    (clear : ∀ y ∈ older, independent x y) :
    put x (forward older ram) = forward older (put x ram) := by
  induction older with
  | nil => rfl
  | cons y ys ih =>
    rw [forward,forward,commute x y _ (clear _ (.head _)),ih (fun z h => clear z (.tail _ h))]

theorem stable {q q' : Queue} (h : Drain q q') : read q' = read q := by
  cases h with
  | pick ram pre post x clear =>
    unfold read
    induction pre with
    | nil => exact (bypass ram x post clear).symm
    | cons y ys ih => exact congrArg (put y) ih

-- A response can be sampled before any number of drains. Only newer
-- writes not interfering with the sampled address may retire meanwhile.
inductive Between (k : Key) : Queue → Queue → Prop
  | refl (q) : Between k q q
  | drain {q t u} : Between k q t → Drain t u → Between k q u
  | away {q t} (e : Event) : Between k q t → k ≠ index e.addr → Between k q (retire t e)

theorem sampled {q t : Queue} {k : Key} (path : Between k q t) :
    read q k = read t k := by
  induction path with
  | refl => rfl
  | drain _ h ih => rw [stable h,ih]
  | away e _ ne ih =>
    rw [ih,retire]
    split
    · rfl
    · exact (if_pos ne).symm

-- Reordering two conflicting stores would let the stale word win.
example :
    let ram : Ram := fun _ => 0
    let a : Write := ⟨3,~~~0,1⟩
    let b : Write := ⟨3,~~~0,2⟩
    ¬ independent b a ∧ forward [b,a] ram 3 = 2 ∧ forward [a] (put b ram) 3 = 1 := by
  unfold independent
  decide

end SailBridge.StoreBuffer
