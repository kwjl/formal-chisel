import CIRCTSSA

/-!
Canonical, size-independent transport for the complete normalized graph.
No host integer limit, page shape, endianness, hash or compiler oracle.
Length-delimit arrays (including widths) independently so even malformed
graphs have an exact round trip. Validation of typing is a separate step.
-/
namespace CIRCTSSA.Wire
set_option maxHeartbeats 1500000
abbrev Bytes := List UInt8
abbrev Reader (α : Type) := Bytes → Option (α × Bytes)

def put (n : Nat) (tail : Bytes) : Bytes :=
  if _h : n < 128 then UInt8.ofNat n :: tail
  else UInt8.ofNat (n % 128 + 128) :: put (n / 128) tail
termination_by n
decreasing_by omega

-- The shared ROM contains fields hundreds of thousands of bits wide.
-- Tail recursion is needed even for a single instruction.
def putLoop (n : Nat) (acc t : Bytes) : Bytes :=
  if _h : n < 128 then acc.reverseAux (UInt8.ofNat n :: t)
  else putLoop (n / 128) (UInt8.ofNat (n % 128 + 128) :: acc) t
termination_by n
decreasing_by omega

theorem putLoop_eq (n : Nat) (acc t : Bytes) :
    putLoop n acc t = acc.reverse ++ put n t := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rw [putLoop, put]
    split
    · simp [List.reverseAux_eq]
    · rw [ih _ (by omega)]
      simp

def fast (n : Nat) (t : Bytes) := putLoop n [] t

@[csimp] theorem putFast : put = fast := by
  funext n t
  simp [fast, putLoop_eq]

def getLoop (mul acc : Nat) : Reader Nat
  | [] => none
  | b :: bs =>
    if b.toNat < 128 then some (acc + mul * b.toNat, bs)
    else getLoop (mul * 128) (acc + mul * (b.toNat - 128)) bs

def get := getLoop 1 0

theorem getLoop_put (n mul acc : Nat) (tail : Bytes) :
    getLoop mul acc (put n tail) = some (acc + mul * n, tail) := by
  induction n using Nat.strongRecOn generalizing mul acc with
  | ind n ih =>
    rw [put]
    split
    · rw [getLoop, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
    · rw [getLoop, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_neg (by omega),
        ih (n / 128) (by omega)]
      simp only [Nat.add_sub_cancel, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

theorem get_put (n : Nat) (tail : Bytes) : get (put n tail) = some (n, tail) := by
  simp [get, getLoop_put]

def tag : Kind → Nat
  | .ugt => 24 | .uge => 25 | .sgt => 26 | .sge => 27
  | .invalid n => 28 + n
  | k => code k

def name (k : Nat) : Kind :=
  if k ≥ 28 then .invalid (k - 28) else
  match k with
  | 24 => .ugt | 25 => .uge | 26 => .sgt | 27 => .sge
  | n => kind n

theorem name_tag (k : Kind) : name (tag k) = k := by
  cases k <;> first | rfl | simp [name, tag]

def row (o : Node) (t : Bytes) :=
  put (tag o.tag) (put o.width (put o.a (put o.b (put o.c t))))

def node : Reader Node := fun bs => do
  let (k, bs) ← get bs
  let (w, bs) ← get bs
  let (a, bs) ← get bs
  let (b, bs) ← get bs
  let (c, bs) ← get bs
  return (⟨name k,w,a,b,c⟩,bs)

theorem node_row (o : Node) (t : Bytes) : node (row o t) = some (o,t) := by
  simp [node, row, get_put, name_tag]

def many (p : Reader α) : Nat → List α → Reader (List α)
  | 0, acc, bs => some (acc.reverse, bs)
  | n+1, acc, bs =>
    match p bs with
    | none => none
    | some (a,t) => many p n (a::acc) t

def pack (f : α → Bytes → Bytes) (xs : List α) (bs : Bytes) :=
  put xs.length (xs.foldr f bs)

def unpack (p : Reader α) : Reader (List α) := fun bs => do
  let (n,t) ← get bs
  many p n [] t

theorem unpack_pack {f : α → Bytes → Bytes} {p : Reader α}
    (h : ∀ a t, p (f a t) = some (a,t)) (xs : List α) (bs : Bytes) :
    unpack p (pack f xs bs) = some (xs,bs) := by
  suffices ∀ acc, many p xs.length acc (xs.foldr f bs) = some (acc.reverse ++ xs,bs) by
    simp [unpack, pack, get_put, this []]
  induction xs with
  | nil => simp [many]
  | cons a xs ih => intro acc; simp [many, h, ih]

def serialize (g : Graph) : ByteArray :=
  ⟨(pack put g.inputs.toList (pack put g.outputs.toList (pack put g.state.toList
    (pack row g.body (pack put g.yields (pack put g.widths.toList [])))))).toArray⟩

def parse (bs : Bytes) : Option Graph := do
  let (i,bs) ← unpack get bs
  let (o,bs) ← unpack get bs
  let (s,bs) ← unpack get bs
  let (b,bs) ← unpack node bs
  let (y,bs) ← unpack get bs
  let (w,[]) ← unpack get bs | none
  return ⟨i.toArray,o.toArray,s.toArray,b,y,w.toArray⟩

-- Require the shortest encoding of every field, including list lengths.
def decode (bs : ByteArray) : Option Graph := do
  let g ← parse bs.data.toList
  if (serialize g).data == bs.data then some g else none

theorem roundtrip (g : Graph) : decode (serialize g) = some g := by
  have h : parse (serialize g).data.toList = some g := by
    simp [serialize, parse, unpack_pack get_put, unpack_pack node_row]
  simp [decode, h]

theorem exactBytes (bs : ByteArray) (g : Graph) :
    decode bs = some g ↔ bs = serialize g := by
  refine ⟨?_, fun e => e ▸ roundtrip g⟩
  unfold decode
  cases parse bs.data.toList with
  | none => simp
  | some a =>
    simp only [bind, Option.bind]
    split
    · intro h
      cases h
      exact ByteArray.ext (by symm; exact beq_iff_eq.mp (by assumption))
    · simp

theorem injective {g h : Graph} (e : serialize g = serialize h) : g = h :=
  Option.some.inj ((roundtrip g).symm.trans ((congrArg decode e).trans (roundtrip h)))

end CIRCTSSA.Wire
