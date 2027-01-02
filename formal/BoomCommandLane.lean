import BoomCommand
import SVProjection

namespace CIRCTSSA.Command
open Private Private.Ports
open BoomSRAM (join)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

-- Keep the five original operands, even for a disabled port. Missing
-- optional operands have the same zero-width lookup as MemorySource.
structure Spec where
  lanes : Nat
  bits : Nat
  lane : Nat
  rw : Bool
  en : MemorySource.Expr
  addr : MemorySource.Expr
  data : MemorySource.Expr
  mask : MemorySource.Expr
  mode : MemorySource.Expr

def source (s : MemorySource.Bank) (m : BoomSRAM.Bank) (j : Nat) : Spec :=
  let id := MemorySource.stem s m.lanes j
  let get := MemorySource.lookup s
  ⟨m.lanes,m.bits,j%m.lanes,MemorySource.rwPort s,get (join [id,"_en"]),
    get (join [id,"_addr"]),get (MemorySource.dataName s id),get (MemorySource.maskName s id),
    get "RW0_wmode"⟩

def Spec.sample (s : Spec) (f : MemorySource.Nets) : Row.Command :=
  ⟨s.en.eval f == 1 && (s.lanes == 1 || (s.mask.eval f).testBit s.lane) &&
    (!s.rw || s.mode.eval f == 1),s.addr.eval f,
    (s.data.eval f >>> (s.lane*s.bits)) % 2^s.bits,s.lane⟩

theorem issued (s : MemorySource.Bank) (m : BoomSRAM.Bank) (j : Nat) (f : MemorySource.Nets) :
    let cmd := MemorySource.issue s m f j
    (source s m j).sample f = ⟨cmd.enable,cmd.addr,cmd.data,j%m.lanes⟩ := rfl

def inventory (hw : Bool) : List (List Spec) :=
  let banks := if hw then MemorySource.hw else MemorySource.firrtl
  let leaves := if hw then BoomSRAM.hw else BoomSRAM.firrtl
  ((banks.zip BoomFullTrace.attachments).drop 5).map fun (s,_,l,r) =>
    match leaves[if hw then l else r]? with
    | none => []
    | some p => (List.range p.bank.writes.length).map (source s.wiring p.bank)

structure Port where
  lanes : Nat
  bits : Nat
  rw : Bool
  en : Term
  addr : Term
  data : Term
  mask : Term
  mode : Term

structure Lane where
  port : Port
  lane : Nat
  en : Nat
  addr : Nat
  data : Nat

def Lane.spec (l : Lane) : Spec :=
  let p := l.port
  ⟨p.lanes,p.bits,l.lane,p.rw,p.en.expr,p.addr.expr,p.data.expr,p.mask.expr,p.mode.expr⟩

def Lane.masked (l : Lane) : Term :=
  if l.port.lanes == 1 then l.port.en else conj l.port.en (bit l.port.mask l.lane)

def Lane.guard (l : Lane) : Term :=
  if l.port.rw then conj l.masked l.port.mode else l.masked

def Lane.enablePin (l : Lane) (d : Design) :=
  let i := if l.port.rw then a d l.en else l.en
  if l.port.lanes == 1 then i else a d i

def single (x : Term) (d : Design) (ρ : Names) (i : Nat) :=
  x.check d ρ i && sized d i 1

def Lane.check (d : Design) (ρ : Names) (l : Lane) :=
  l.guard.check d ρ l.en && sized d l.en 1 &&
  l.port.en.expr.width == 1 && l.masked.expr.width == 1 &&
  (!l.port.rw || l.port.mode.expr.width == 1) &&
  single l.port.en d ρ (l.enablePin d) &&
  (!l.port.rw || single l.port.mode d ρ (b d l.en)) &&
  l.port.addr.check d ρ l.addr &&
  (if l.port.lanes == 1 then l.lane == 0 && l.port.data.check d ρ l.data &&
    sized d l.data l.port.bits
  else node d l.data ⟨.extract,l.port.bits,a d l.data,l.lane*l.port.bits,0⟩ &&
    l.port.data.check d ρ (a d l.data))

def Lane.graph (d : Design) (f : Nat → Nat) (l : Lane) : Row.Command :=
  ⟨Row.bit d f l.en,Row.word d f l.addr,Row.word d f l.data,l.lane⟩

theorem bitTest (x n : Nat) : ((x >>> n) % 2 == 1) = x.testBit n := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  exact Bool.eq_iff_iff.mpr (by simp)

-- Test the low bit through each conjunction. This also covers a bare
-- enable, which has no intermediate node in the one-lane case.
def active (x : Nat) := (x.testBit 0)
theorem activeBit (x : Nat) (h : x < 2) : active x = (x == 1) := by
  rcases (show x = 0 ∨ x = 1 by omega) with e|e <;> rw [e] <;> rfl

theorem conjunction (x y : Term) (f : MemorySource.Nets) (hx : x.expr.width = 1)
    (hy : y.expr.width = 1) :
    active ((conj x y).expr.eval f) = (active (x.expr.eval f) && active (y.expr.eval f)) := by
  change active ((x.expr.eval f &&& y.expr.eval f) % 2^(max x.expr.width y.expr.width)) = _
  rw [hx,hy]
  change active ((_ &&& _) % 2) = _
  unfold active
  rw [show ∀ n : Nat, (n%2).testBit 0 = n.testBit 0 by intro n; simp [Nat.testBit_zero],
    Nat.testBit_and]

-- Width checks on the actual checked expressions (including literals)
-- supply a semantic bound even when the source expression is a mux.
theorem maskedEq (l : Lane) (f : MemorySource.Nets) (he : l.port.en.expr.width = 1) :
    active (l.masked.expr.eval f) =
      (active (l.port.en.expr.eval f) &&
        (l.port.lanes == 1 || (l.port.mask.expr.eval f).testBit l.lane)) := by
  unfold Lane.masked
  split
  · simp_all
  · rw [conjunction _ _ _ he rfl]
    simp only [bit,MemorySource.bit]
    rw [activeBit _ (Nat.mod_lt _ (by decide)),bitTest]
    rename_i h
    rw [Bool.eq_false_iff.mpr h,Bool.false_or]

theorem guardEq (l : Lane) (f : MemorySource.Nets) (he : l.port.en.expr.width = 1)
    (hm : l.masked.expr.width = 1) (hw : (!l.port.rw || l.port.mode.expr.width == 1) = true) :
    active (l.guard.expr.eval f) =
      (active (l.port.en.expr.eval f) &&
        (l.port.lanes == 1 || (l.port.mask.expr.eval f).testBit l.lane) &&
        (!l.port.rw || active (l.port.mode.expr.eval f))) := by
  unfold Lane.guard
  split
  · rename_i h
    simp only [h,Bool.not_true,Bool.false_or,beq_iff_eq] at hw
    rw [conjunction _ _ _ hm hw,maskedEq l f he]
    simp [h]
  · rw [maskedEq l f he]
    simp_all

theorem singleBit {d : Design} (ok : d.Checked) (f : Nat → Nat) {ρ : Names} {i : Nat} {x : Term}
    (h : single x d ρ i = true) :
    active (x.expr.eval (nets d f ρ)) = (x.expr.eval (nets d f ρ) == 1) := by
  simp only [single,Bool.and_eq_true] at h
  rw [x.sound ok f ρ _ h.1]
  exact activeBit _ (bound ok f h.2)

theorem modeBit {d : Design} (ok : d.Checked) (f : Nat → Nat) {ρ : Names} {i : Nat} {p : Port}
    (h : (!p.rw || single p.mode d ρ i) = true) :
    (!p.rw || active (p.mode.expr.eval (nets d f ρ))) =
    (!p.rw || p.mode.expr.eval (nets d f ρ) == 1) := by
  cases e : p.rw
  · rfl
  · simp only [e,Bool.not_true,Bool.false_or] at h
    rw [singleBit ok f h]

theorem correct {d : Design} (ok : d.Checked) (f : Nat → Nat) {ρ : Names} {l : Lane}
    (h : Lane.check d ρ l = true) :
    l.spec.sample (nets d f ρ) = l.graph d f := by
  unfold Lane.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg,hs⟩,he⟩,hm⟩,hw⟩,se⟩,sw⟩,ad⟩,da⟩ := h
  have g := guardEq l (nets d f ρ) (eq_of_beq he) (eq_of_beq hm) hw
  rw [l.guard.sound ok f ρ _ hg,singleBit ok f se,modeBit ok f sw] at g
  have en : active (Row.word d f l.en) = Row.bit d f l.en := by
    obtain ⟨lo,w⟩ := of_decide_eq_true hs
    rw [Row.flag ok f _ lo w]
    cases Row.bit d f l.en <;> rfl
  dsimp only [Lane.spec,Spec.sample,Lane.graph]
  rw [← g,en,l.port.addr.sound ok f ρ _ ad]
  congr 1
  split at da <;> simp only [Bool.and_eq_true] at da
  · obtain ⟨⟨hl,hd⟩,sz⟩ := da
    rw [eq_of_beq hl,Nat.zero_mul,Nat.shiftRight_zero,l.port.data.sound ok f ρ _ hd,
        Nat.mod_eq_of_lt (bound ok f sz)]
  · rw [l.port.data.sound ok f ρ _ da.2,Nat.shiftRight_eq_div_pow]
    exact (gate f da.1).symm

structure Bank where
  names : List (String × Nat)
  lanes : List Lane

def Bank.env (s : Bank) (name : String) :=
  (s.names.lookup name).getD 0

def Bank.check (d : Design) (s : Bank) :=
  s.lanes.all (Lane.check d s.env)

def Bank.sample (d : Design) (f : Nat → Nat) (s : Bank) :=
  s.lanes.map (fun l => l.spec.sample (nets d f s.env))

def Bank.graph (d : Design) (f : Nat → Nat) (s : Bank) := s.lanes.map (Lane.graph d f)

theorem sampled {d : Design} (ok : d.Checked) (f : Nat → Nat) (s : Bank)
    (h : Bank.check d s = true) : Bank.sample d f s = Bank.graph d f s := by
  apply List.map_congr_left
  intro l hl
  exact correct ok f (List.all_eq_true.mp h l hl)

-- The packed private controller projects some wide native words only
-- after these sites. Replace all three operands at their physical widths
-- before the original frame, clear, projection and feedback logic runs.
abbrev Raw := Nat → (w : Nat) → BitVec w

def replace (r : Raw) (i x : Nat) : Raw :=
  fun j w => if j == i then BitVec.ofNat w x else r j w

def install (d : Design) (f : Nat → Nat) (ρ : Names) (r : Raw) (l : Lane) :=
  let q := l.spec.sample (nets d f ρ)
  replace (replace (replace r l.en q.enable.toNat) l.addr q.address) l.data q.data

theorem put (d : Design) (f : Nat → Nat) (i : Nat) :
    replace (Logic.raw d f) i (Row.word d f i) = Logic.raw d f := by
  funext j w
  unfold replace
  split
  · rename_i h
    rw [eq_of_beq h]
    rfl
  · rfl

theorem installed {d : Design} (ok : d.Checked) (f : Nat → Nat) {ρ : Names} {l : Lane}
    (h : Lane.check d ρ l = true) :
    install d f ρ (Logic.raw d f) l = Logic.raw d f := by
  have hs := h
  simp only [Lane.check,Bool.and_eq_true] at hs
  have sz : sized d l.en 1 = true := hs.1.1.1.1.1.1.1.2
  obtain ⟨lo,w⟩ := of_decide_eq_true sz
  simp only [install,correct ok f h,Lane.graph,← Row.flag ok f _ lo w,put]

theorem holds {α β : Type} (step : β → α → β) (z : β) (xs : List α)
    (h : ∀ x ∈ xs, step z x = z) : xs.foldl step z = z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,h _ (by simp)]
    exact ih fun y hy => h y (by simp [hy])

def applyAll (d : Design) (f : Nat → Nat) (bs : List Bank) (r : Raw) :=
  bs.foldl (fun x s => s.lanes.foldl (install d f s.env) x) r

theorem stable {d : Design} (ok : d.Checked) (f : Nat → Nat) {bs : List Bank}
    (h : bs.all (Bank.check d) = true) :
    applyAll d f bs (Logic.raw d f) = Logic.raw d f := by
  apply holds
  intro s hs
  apply holds
  intro l hl
  exact installed ok f (List.all_eq_true.mp (List.all_eq_true.mp h _ hs) l hl)

end
end CIRCTSSA.Command
