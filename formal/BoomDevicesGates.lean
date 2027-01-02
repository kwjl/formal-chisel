import BoomBusLink

/- Check repeated banks at their output pins rather than replaying the
   complete shared fabric once per bit. A leaf is an explicit cut point.
   The inductive proof checks every intermediate gate and topological edge. -/
namespace BoomDevices
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Private.Next (prior)
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

inductive Bin where
  | band | bor | xor | eq | ne | cat | add | shl

def Bin.op : Bin → Kind
  | .band => .and | .bor => .or | .xor => .xor | .eq => .eq
  | .ne => .ne | .cat => .concat | .add => .add | .shl => .shl

def Bin.apply (w k x y : Nat) : Bin → Nat
  | .band => x &&& y | .bor => x ||| y | .xor => x ^^^ y
  | .eq => (x == y).toNat | .ne => (x != y).toNat
  | .cat => (x * 2^k) ||| y | .add => (x+y) % 2^w
  | .shl => if y < w then (x * 2^y) % 2^w else 0

inductive Gate where
  | pin (i : Nat)
  | lit (w x : Nat)
  | bits (w lo : Nat) (a : Gate)
  | fill (w : Nat) (a : Gate)
  | op (o : Bin) (w k : Nat) (a b : Gate)
  | sel (w : Nat) (a b c : Gate)

namespace Gate

def eval (v : Array Nat) : Gate → Nat
  | pin i => v[i]!
  | lit _ x => x
  | bits w lo a => slice (eval v a) lo w
  | fill w a => eval v a * ((2^w-1)/(2^1-1))
  | op o w k a b => o.apply w k (eval v a) (eval v b)
  | sel _ a b c => if eval v a = 0 then eval v c else eval v b

def check (i : Nat) (e : Gate) : Bool :=
  let n := raw.node i
  let atGate := fun o => decide (1266 ≤ i ∧ i < 88809 ∧ n = o)
  match e with
  | pin j => i == j
  | lit w x => atGate ⟨.constant,w,x,0,0⟩
  | bits w lo a => atGate ⟨.extract,w,n.a,lo,0⟩ && decide (n.a < i) && check n.a a
  | fill w a => atGate ⟨.replicate,w,n.a,1,0⟩ && decide (n.a < i) && check n.a a
  | op o w k a b => atGate ⟨o.op,w,n.a,n.b,k⟩ && decide (n.a < i ∧ n.b < i) &&
      check n.a a && check n.b b
  | sel w a b c => atGate ⟨.mux,w,n.a,n.b,n.c⟩ && decide (n.a < i ∧ n.b < i ∧ n.c < i) &&
      check n.a a && check n.b b && check n.c c

theorem sound {v : Array Nat} (h : Live v) (i : Nat) (e : Gate)
    (ok : check i e) : v[i]! = eval v e := by
  induction e generalizing i <;> simp only [check, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  case pin j => subst j; rfl
  case lit => exact h.atNode i _ ok.2.2 ok.1 ok.2.1
  case bits _ _ _ ih =>
    obtain ⟨⟨⟨lo,hi,e⟩,aa⟩,ca⟩ := ok
    rw [h.atNode i _ e lo hi]
    simp only [denote,prior _ aa,ih _ ca,eval]
  case fill _ _ ih =>
    obtain ⟨⟨⟨lo,hi,e⟩,aa⟩,ca⟩ := ok
    rw [h.atNode i _ e lo hi]
    simp only [denote,prior _ aa,ih _ ca,eval]
  case op o _ _ _ _ ia ib =>
    obtain ⟨⟨⟨⟨lo,hi,e⟩,aa,ab⟩,ca⟩,cb⟩ := ok
    rw [h.atNode i _ e lo hi]
    cases o <;> simp only [Bin.op,denote,prior _ aa,prior _ ab,ia _ ca,ib _ cb,eval,Bin.apply]
  case sel _ _ _ _ ia ib ic =>
    obtain ⟨⟨⟨⟨⟨lo,hi,e⟩,aa,ab,ac⟩,ca⟩,cb⟩,cc⟩ := ok
    rw [h.atNode i _ e lo hi]
    simp only [denote,prior _ aa,prior _ ab,prior _ ac,ia _ ca,ib _ cb,ic _ cc,eval]

def both := op .band 1 0
def either := op .bor 1 0
def inv (x : Gate) := op .xor 1 0 x (lit 1 1)
def hit (w : Nat) (x : Gate) (a : Nat) := op .eq 1 w x (lit w a)
def any (w : Nat) (x : Gate) := op .ne 1 w x (lit w 0)
end Gate
end BoomDevices
