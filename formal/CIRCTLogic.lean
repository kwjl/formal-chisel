import CIRCTBank

/- Small, compositional rules for reconstructing the tile bank definitions.
   A term generator supplies dependencies and candidate opcodes. Every rule
   checks the actual graph node, stage bounds and operand values. -/
namespace CIRCTSSA.Private.Logic
open BitVec Ports
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def valid (d : Design) (i a b c : Nat) :=
  Nat.ble d.base i && Nat.ble (i+1) d.limit && Nat.ble (a+1) i &&
  Nat.ble (b+1) i && Nat.ble (c+1) i

theorem check {d : Design} {i a b c : Nat} (h : valid d i a b c = true) :
    d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq] at h
  omega

theorem input (d : Design) (f : Nat → Nat) (i w : Nat)
    (h : Nat.ble (i+1) d.base = true) (size : d.named.width i = w) :
    Holds d f i (BitVec.ofNat w (f i)) := initial d f _ _ (Nat.ble_eq.mp h) size

theorem flag (d : Design) (f : Nat → Nat) (i : Nat) (x : BitVec 1)
    (h : Holds d f i x) : Holds d f i (ofBool (x.getLsbD 0)) := by rw [back]; exact h

theorem literal (d : Design) (f : Nat → Nat) (i w n : Nat)
    (ok : valid d i 0 0 0 = true) (op : d.named.node i = ⟨.constant,w,n,0,0⟩)
    (fits : Nat.ble (n+1) (2^w) = true) : Holds d f i (BitVec.ofNat w n) := by
  obtain ⟨l,h,_⟩ := check ok
  exact gate l h op (by simp [denote, Nat.mod_eq_of_lt (show n < 2^w from Nat.ble_eq.mp fits)])

theorem constant (d : Design) (f : Nat → Nat) (i : Nat) (x : Bool)
    (ok : valid d i 0 0 0 = true) (op : d.named.node i = ⟨.constant,1,x.toNat,0,0⟩) :
    Holds d f i (ofBool x) := by
  obtain ⟨l,h,_⟩ := check ok
  exact gate l h op (by simp [denote])

theorem sign (w : Nat) (x y : BitVec w) :
    signedLT x.toNat y.toNat w (decide (x.toNat < y.toNat)) = (x.slt y).toNat ∧
    signedLT x.toNat y.toNat w (decide (x.toNat ≤ y.toNat)) = (x.sle y).toNat := by
  have sx : x.toNat.testBit (w - 1) = x.msb := (msb_eq_getLsbD_last x).symm
  have sy : y.toNat.testBit (w - 1) = y.msb := (msb_eq_getLsbD_last y).symm
  simp [signedLT, sx, sy, BitVec.slt, BitVec.sle]
  cases hx : x.msb <;> cases hy : y.msb
  · simp [toInt_eq_msb_cond, hx, hy]
  · have h := Int.lt_of_lt_of_le (toInt_neg_of_msb_true hy) (toInt_nonneg_of_msb_false hx)
    simp [Int.not_le.mpr h, Int.not_lt.mpr (Int.le_of_lt h)]
  · have h := Int.lt_of_lt_of_le (toInt_neg_of_msb_true hx) (toInt_nonneg_of_msb_false hy)
    simp [h, Int.le_of_lt h]
  · simp [toInt_eq_msb_cond, hx, hy]

-- The result of a bank is packed in the same concatenation tree as its
-- original definition. Each leaf is a specific verified register yield.
def cell (d : Design) (f : Nat → Nat) (j w : Nat) :=
  BitVec.ofNat w ((run d.graph (regs d f) (pins d f)).2[j]!)

theorem capture (d : Design) (f : Nat → Nat) (i j w : Nat) (x : BitVec w)
    (h : Holds d f i x) (hi : Nat.ble (i+1) d.limit = true)
    (hj : Nat.ble (j+1) d.regs = true) (pin : Next.slot d j = i) :
    cell d f j w = x := saved h (Nat.ble_eq.mp hi) j (Nat.ble_eq.mp hj) pin

theorem join (n m : Nat) (a b : BitVec n) (c d : BitVec m) (h : a = b) (g : c = d) :
    a ++ c = b ++ d := by rw [h,g]

-- Operations

theorem bAnd (d : Design) (f : Nat → Nat) (i a b  : Nat)
    (x : Bool) (y : Bool)
    (ha : Holds d f a (ofBool x)) (hb : Holds d f b (ofBool y))
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.and,1,a,b,0⟩) :
    Holds d f i (ofBool (x && y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact logicalAnd x y ea eb

theorem wAnd (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.and,n,a,b,0⟩) :
    Holds d f i (x &&& y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact wordAnd x y ea eb

theorem bOr (d : Design) (f : Nat → Nat) (i a b  : Nat)
    (x : Bool) (y : Bool)
    (ha : Holds d f a (ofBool x)) (hb : Holds d f b (ofBool y))
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.or,1,a,b,0⟩) :
    Holds d f i (ofBool (x || y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact logicalOr x y ea eb

theorem wOr (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.or,n,a,b,0⟩) :
    Holds d f i (x ||| y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact wordOr x y ea eb

theorem bXor (d : Design) (f : Nat → Nat) (i a b  : Nat)
    (x : Bool) (y : Bool)
    (ha : Holds d f a (ofBool x)) (hb : Holds d f b (ofBool y))
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.xor,1,a,b,0⟩) :
    Holds d f i (ofBool (x ^^ y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact logicalXor x y ea eb

theorem wXor (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.xor,n,a,b,0⟩) :
    Holds d f i (x ^^^ y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact wordXor x y ea eb

theorem wadd (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.add,n,a,b,0⟩) :
    Holds d f i (x + y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact addWord x y ea eb

theorem wsub (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.sub,n,a,b,0⟩) :
    Holds d f i (x - y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact subtract x y ea eb

theorem wmul (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.mul,n,a,b,0⟩) :
    Holds d f i (x * y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp [denote, ea, eb]

theorem wshl (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.shl,n,a,b,0⟩) :
    Holds d f i (x <<< y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact shiftLeftWord x y ea eb

theorem wshru (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.shru,n,a,b,0⟩) :
    Holds d f i (x >>> y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact shift x y ea eb

theorem wshrs (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.shrs,n,a,b,0⟩) :
    Holds d f i (BitVec.sshiftRight' x y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb]
  exact NativeRewrite.ssaSignedRight x y

theorem cat (d : Design) (f : Nat → Nat) (i a b n m : Nat)
    (x : BitVec n) (y : BitVec m)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.concat,n+m,a,b,m⟩) :
    Holds d f i (x ++ y) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact Ports.append x y ea eb

theorem bMux (d : Design) (f : Nat → Nat) (i a b c  : Nat)
    (x : Bool) (y : Bool) (z : Bool)
    (ha : Holds d f a (ofBool x)) (hb : Holds d f b (ofBool y)) (hc : Holds d f c (ofBool z))
    (ok : valid d i a b c = true) (op : d.named.node i = ⟨.mux,1,a,b,c⟩) :
    Holds d f i (ofBool (bif x then y else z)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  have ec := Ports.read hc l h lc
  exact selectBit x y z ea eb ec

theorem wMux (d : Design) (f : Nat → Nat) (i a b c n : Nat)
    (x : Bool) (y : BitVec n) (z : BitVec n)
    (ha : Holds d f a (ofBool x)) (hb : Holds d f b y) (hc : Holds d f c z)
    (ok : valid d i a b c = true) (op : d.named.node i = ⟨.mux,n,a,b,c⟩) :
    Holds d f i (bif x then y else z) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  have ec := Ports.read hc l h lc
  exact Ports.select x y z ea eb ec

theorem bExt (d : Design) (f : Nat → Nat) (i a n off : Nat)
    (x : BitVec n)
    (ha : Holds d f a x)
    (ok : valid d i a 0 0 = true) (op : d.named.node i = ⟨.extract,1,a,off,0⟩) :
    Holds d f i (ofBool (x.getLsbD off)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  exact partBit x ea

theorem wExt (d : Design) (f : Nat → Nat) (i a n off k : Nat)
    (x : BitVec n)
    (ha : Holds d f a x)
    (ok : valid d i a 0 0 = true) (op : d.named.node i = ⟨.extract,k,a,off,0⟩) :
    Holds d f i (x.extractLsb' off k) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  exact part x ea

theorem castWord (d : Design) (f : Nat → Nat) (i a n : Nat)
    (x : BitVec n)
    (ha : Holds d f a x)
    (ok : valid d i a 0 0 = true) (op : d.named.node i = ⟨.bitcast,n,a,0,0⟩) :
    Holds d f i (x) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  exact ea

theorem cmpeq (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.eq,1,a,b,n⟩) :
    Holds d f i (ofBool (x == y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact Ports.equal x y ea eb

theorem cmpne (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.ne,1,a,b,n⟩) :
    Holds d f i (ofBool (x != y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  exact unequal x y ea eb

theorem cmpult (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.ult,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.ult x y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  rfl

theorem cmpule (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.ule,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.ule x y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  rfl

theorem cmpugt (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.ugt,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.ult y x)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  rfl

theorem cmpuge (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.uge,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.ule y x)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  rfl

theorem cmpslt (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.slt,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.slt x y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  exact (sign n x y).1

theorem cmpsgt (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.sgt,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.slt y x)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  exact (sign n y x).1

theorem cmpsle (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.sle,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.sle x y)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  exact (sign n x y).2

theorem cmpsge (d : Design) (f : Nat → Nat) (i a b n : Nat)
    (x : BitVec n) (y : BitVec n)
    (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.sge,1,a,b,n⟩) :
    Holds d f i (ofBool (BitVec.sle y x)) := by
  obtain ⟨l,h,la,lb,lc⟩ := check ok
  apply gate l h op
  have ea := Ports.read ha l h la
  have eb := Ports.read hb l h lb
  simp only [denote, ea, eb, toNat_ofBool]
  exact (sign n y x).2

-- A packed array read with a full address space or with an upper bound.
theorem shifted {n m k : Nat} (x : BitVec n) (y : BitVec m)
    (pos : 0 < k) (pad : Nat) (hp : m ≤ pad)
    (fits : 2^m * k ≤ 2^pad) :
    (BitVec.extractLsb' 0 k (x >>> ((BitVec.setWidth pad y) * (BitVec.ofNat pad k)))).toNat =
    slice x.toNat (y.toNat * k) k := by
  have p : y.toNat * k < 2^pad := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right y.isLt pos) fits
  have u : (y.setWidth pad * (BitVec.ofNat pad k)).toNat = y.toNat * k := by
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le hp, BitVec.toNat_ofNat,
      Nat.mul_mod_mod, Nat.mod_eq_of_lt p]
  simp [BitVec.ushiftRight_eq', u, extractLsb', slice, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt p]

def scale (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(w*n) + scale w n

theorem repeat_nat {w : Nat} (x : BitVec w) (n : Nat) :
    (x.replicate n).toNat = x.toNat * scale w n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [replicate_succ, toNat_cast, toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (x.replicate n).isLt,
        Nat.shiftLeft_eq, ih, scale, Nat.mul_add]

theorem repeatWord (d : Design) (f : Nat → Nat) (i a n m : Nat) (x : BitVec n)
    (ha : Holds d f a x) (ok : valid d i a 0 0 = true)
    (op : d.named.node i = ⟨.replicate,n*m,a,n,0⟩)
    (factor : Nat.beq ((2^(n*m)-1)/(2^n-1)) (scale n m) = true) :
    Holds d f i (x.replicate m) := by
  obtain ⟨l,h,la,_⟩ := check ok
  apply gate l h op
  simp only [denote, Ports.read ha l h la, repeat_nat, Nat.eq_of_beq_eq_true factor]

theorem lookup (d : Design) (f : Nat → Nat) (i a b n m k pad : Nat)
    (x : BitVec n) (y : BitVec m) (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.arrayGet,k,a,b,0⟩)
    (size : d.named.width a = n)
    (good : (Nat.ble m pad && Nat.ble (2^m*k) (2^pad) && Nat.ble (2^m*k) n && Nat.ble 1 k) = true) :
    Holds d f i (BitVec.extractLsb' 0 k (x >>> ((BitVec.setWidth pad y) * (BitVec.ofNat pad k)))) := by
  obtain ⟨l,h,la,lb,_⟩ := check ok
  simp only [Bool.and_eq_true, Nat.ble_eq] at good
  have lt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right y.isLt good.2) good.1.2
  apply gate l h op
  simp only [denote, Ports.read ha l h la, Ports.read hb l h lb, Ports.width d a n (by omega) size,
      lt, if_true, shifted x y good.2 pad good.1.1.1 good.1.1.2]

theorem guarded (d : Design) (f : Nat → Nat) (i a b n m k pad rows : Nat)
    (x : BitVec n) (y : BitVec m) (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.arrayGet,k,a,b,0⟩)
    (size : d.named.width a = n)
    (good : (Nat.ble m pad && Nat.ble (2^m*k) (2^pad) && Nat.beq (rows*k) n &&
      Nat.ble (rows+1) (2^m) && Nat.ble 1 k) = true) :
    Holds d f i (bif BitVec.ult y (BitVec.ofNat m rows) then
        BitVec.extractLsb' 0 k (x >>> ((BitVec.setWidth pad y) * (BitVec.ofNat pad k)))
      else BitVec.ofNat k 0) := by
  obtain ⟨l,h,la,lb,_⟩ := check ok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at good
  have eq : y.toNat*k < n ↔ y.toNat < rows := by rw [← good.1.1.2, Nat.mul_lt_mul_right good.2]
  apply gate l h op
  simp only [denote, Ports.read ha l h la, Ports.read hb l h lb, Ports.width d a n (by omega) size,
    eq, BitVec.ult, toNat_ofNat, Nat.mod_eq_of_lt (show rows < 2^m from good.1.2)]
  by_cases t : y.toNat < rows
  · simp only [t, decide_true, cond_true, if_true, shifted x y good.2 pad good.1.1.1.1 good.1.1.1.2]
  · simp [t]

theorem same {w : Nat} (x y : BitVec w) : (x == y) = decide (x.toNat = y.toNat) :=
  Bool.eq_iff_iff.mpr (by simp [BitVec.toNat_eq])

theorem small1 (d : Design) (f : Nat → Nat) (i a b k : Nat)
    (x : BitVec (2*k)) (y : BitVec 1) (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.arrayGet,k,a,b,0⟩)
    (size : d.named.width a = 2*k) (pos : Nat.ble 1 k = true) :
    Holds d f i (bif y == BitVec.ofNat 1 1 then x.extractLsb' (1*k) k else (BitVec.extractLsb' 0 k x)) := by
  obtain ⟨l,h,la,lb,_⟩ := check ok
  have lt : y.toNat * k < 2*k := Nat.mul_lt_mul_of_pos_right y.isLt (Nat.ble_eq.mp pos)
  apply gate l h op
  simp only [denote, Ports.read ha l h la, Ports.read hb l h lb, Ports.width d a _ (by omega) size,
    lt, if_true, same, BitVec.toNat_ofNat]
  have cases : y.toNat = 0 ∨ y.toNat = 1 := by omega
  rcases cases with e|e <;>
    simp [e, slice, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

theorem small2 (d : Design) (f : Nat → Nat) (i a b k : Nat)
    (x : BitVec (4*k)) (y : BitVec 2) (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.arrayGet,k,a,b,0⟩)
    (size : d.named.width a = 4*k) (pos : Nat.ble 1 k = true) :
    Holds d f i (bif y == BitVec.ofNat 2 3 then x.extractLsb' (3*k) k else (bif y == BitVec.ofNat 2 2 then x.extractLsb' (2*k) k else (bif y == BitVec.ofNat 2 1 then x.extractLsb' (1*k) k else (BitVec.extractLsb' 0 k x)))) := by
  obtain ⟨l,h,la,lb,_⟩ := check ok
  have lt : y.toNat * k < 4*k := Nat.mul_lt_mul_of_pos_right y.isLt (Nat.ble_eq.mp pos)
  apply gate l h op
  simp only [denote, Ports.read ha l h la, Ports.read hb l h lb, Ports.width d a _ (by omega) size,
    lt, if_true, same, BitVec.toNat_ofNat]
  have cases : y.toNat = 0 ∨ y.toNat = 1 ∨ y.toNat = 2 ∨ y.toNat = 3 := by omega
  rcases cases with e|e|e|e <;>
    simp [e, slice, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

theorem small3 (d : Design) (f : Nat → Nat) (i a b k : Nat)
    (x : BitVec (8*k)) (y : BitVec 3) (ha : Holds d f a x) (hb : Holds d f b y)
    (ok : valid d i a b 0 = true) (op : d.named.node i = ⟨.arrayGet,k,a,b,0⟩)
    (size : d.named.width a = 8*k) (pos : Nat.ble 1 k = true) :
    Holds d f i (bif y == BitVec.ofNat 3 7 then x.extractLsb' (7*k) k else (bif y == BitVec.ofNat 3 6 then x.extractLsb' (6*k) k else (bif y == BitVec.ofNat 3 5 then x.extractLsb' (5*k) k else (bif y == BitVec.ofNat 3 4 then x.extractLsb' (4*k) k else (bif y == BitVec.ofNat 3 3 then x.extractLsb' (3*k) k else (bif y == BitVec.ofNat 3 2 then x.extractLsb' (2*k) k else (bif y == BitVec.ofNat 3 1 then x.extractLsb' (1*k) k else (BitVec.extractLsb' 0 k x)))))))) := by
  obtain ⟨l,h,la,lb,_⟩ := check ok
  have lt : y.toNat * k < 8*k := Nat.mul_lt_mul_of_pos_right y.isLt (Nat.ble_eq.mp pos)
  apply gate l h op
  simp only [denote, Ports.read ha l h la, Ports.read hb l h lb, Ports.width d a _ (by omega) size,
    lt, if_true, same, BitVec.toNat_ofNat]
  have cases : y.toNat = 0 ∨ y.toNat = 1 ∨ y.toNat = 2 ∨ y.toNat = 3 ∨ y.toNat = 4 ∨ y.toNat = 5 ∨ y.toNat = 6 ∨ y.toNat = 7 := by omega
  rcases cases with e|e|e|e|e|e|e|e <;>
    simp [e, slice, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

end CIRCTSSA.Private.Logic
