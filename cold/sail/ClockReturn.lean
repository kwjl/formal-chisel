import QueueRTLViews

/-! Recompute the BOOM integer load return from the input buses, before
the response crosses two registers. Preserve both pointer bits above
the 16 lowest queue entries, including the wrap bit. -/
namespace SailBridge.ClockReplay

inductive Channel where
  | short | refill | bypass | rocket
  deriving DecidableEq, Repr

structure Return where
  source : Channel
  ptr : Nat
  value : Nat
  deriving DecidableEq, Repr

structure Delivery where
  input : Return
  owner : Nat
  dst : Nat
  cycle : Nat
  deriving DecidableEq, Repr

-- Separate the producer inputs, the observed registered LSU output, and
-- the write due on the next clock. An absent result must match a bubble.
structure Bus where
  incoming : Option Return := none
  output : Option (Nat × Nat × Nat) := none
  expected : Option Delivery := none
  write : Option Delivery := none

def advanceBus (cycle : Nat) (prev now : Bus) : Option (Option Delivery) :=
   match prev.incoming, now.output with
    | none, none => pure none
    | some x, some (rob,tag,v) => do
      guard (x.value == v)
      pure (some (Delivery.mk x rob tag (cycle - 1)))
    | _, _ => none

def stage (cycle : Nat) (prev now : Bus) (we : Nat) : Option Bus := do
  guard (prev.expected.isSome == (we % 2 == 1))
  let next ← advanceBus cycle prev now
  return {now with expected := next, write := prev.expected}

theorem physical {c w : Nat} {prev now out : Bus} {t : Delivery}
    (h : stage c prev now w = some out) (driven : out.write = some t) :
    prev.expected = some t ∧ w % 2 = 1 := by
  simp only [stage,guard,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,test,_,_,eq⟩ := h
  cases eq
  change prev.expected = some t at driven
  split at test
  · rename_i yes
    simp [driven] at yes
    exact ⟨driven,yes⟩
  · contradiction

theorem producer {c w : Nat} {prev now out : Bus} {t : Delivery}
    (h : stage c prev now w = some out) (sent : out.expected = some t) :
    prev.incoming = some t.input ∧ now.output = some (t.owner,t.dst,t.input.value) ∧
      t.cycle = c - 1 := by
  simp only [stage,guard,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,y,select,eq⟩ := h
  cases eq
  change y = some t at sent
  subst y
  unfold advanceBus at select
  split at select
  · cases select
  · simp only [guard,bind,Option.bind_eq_some_iff] at select
    obtain ⟨_,test,eq⟩ := select
    split at test
    · rename_i equal
      simp only [beq_iff_eq] at equal
      cases eq
      exact ⟨by assumption,by simp [equal]; assumption,rfl⟩
    · contradiction
  · contradiction

def returnBus (xs : List Nat) : Option Bus := do
  let [hv,hl,hs,ht,hd,rv,rl,rs,rt,rd,block,forward,ft,kind,addr,size,sign,word,
       branch,bad,exc,wx,fp,valid,owner,tag,v] := xs | none
  guard ([hv,hl,hs,rv,rl,rs,block,forward,sign,exc,wx,fp,valid].all (· < 2) &&
         [ht,rt,ft].all (· < 64) && [hd,rd,word,v].all (· < 2^64) &&
         addr < 2^40 && kind < 4 && size < 4 && branch < 65536 && bad < 65536 &&
         owner < 128 && tag < 100)
  let b := BitVec.ofNat 1
  let data := BitVec.ofNat 64
  let (_,_,live,value,ready) := QueueRTLViews.reply (b hv) (b hl) (b hs) (data hd)
    (b rv) (b rl) (b rs) (data rd) (b block) (b forward) (BitVec.ofNat 2 kind)
    (BitVec.ofNat 40 addr) (BitVec.ofNat 2 size) (b sign) (data word)
    (BitVec.ofNat 16 branch) (BitVec.ofNat 16 bad) (b exc) (b wx) (b fp)
  let input ← if live == 0 then pure none else do
    let x ← if hv == 1 && hl == 1 then pure (.short,ht)
      else if ready == 1 && rv == 1 && rl == 1 then pure (.refill,rt)
      else if forward == 1 then pure (.bypass,ft)
      else failure
    guard (x.2 % 32 < 24)
    pure (some (Return.mk x.1 x.2 value.toNat))
  return {incoming := input,output := if valid == 1 then some (owner,tag,v) else none}

end SailBridge.ClockReplay
