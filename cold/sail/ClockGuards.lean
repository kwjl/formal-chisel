import ClockReplay

/-! Necessary conditions for the raw clock decoder to emit memory events.
These facts do not use the Sail trace, an instruction decoder or a
reference data value. -/
namespace SailBridge.ClockReplay

theorem dispatched {f z : Frame} {p row tag rd l st : Nat}
    (h : retire f p row tag rd l st = some z) :
    ∃ x : Entry, f.state.rob[4*row+p]! = some x ∧ x.dst = tag ∧ x.ld = l ∧ x.st = st := by
  simp only [retire,guard,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,x,hx,_,same,_⟩ := h
  split at same
  · rename_i eq
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    exact ⟨x,hx,eq.1.1,eq.1.2,eq.2⟩
  · contradiction

theorem loadOwner {f z : Frame} {p row tag rd : Nat}
    (h : retire f p row tag rd 1 0 = some z) (nz : rd ≠ 0) :
    ∃ x : Entry, f.state.rob[4*row+p]! = some x ∧
       ∃ v : Nat, f.state.rf[tag]! = some v ∧
       ∃ q : Access, f.loads[x.li % 32]! = some q ∧ q.owner = 4*row+p ∧
       ∃ t, publish f p x.pc x.inst rd v 1 0 q.addr q.size q.data = some t := by
  simp only [retire,guard,bind,Option.bind_eq_some_iff,beq_iff_eq,if_true,if_neg nz] at h
  obtain ⟨_,_,x,hx,_,_,rest⟩ := h
  obtain ⟨_,_,v,written,q,read,_,same,t,out,_⟩ := rest
  split at same
  · exact ⟨x,hx,v,written,q,read,by assumption,t,out⟩
  · contradiction

theorem storeOwner {f z : Frame} {p row tag : Nat}
    (h : retire f p row tag 0 0 1 = some z) :
    ∃ x : Entry, f.state.rob[4*row+p]! = some x ∧
       ∃ q : Access, f.stores[x.si]! = some q ∧ q.owner = 4*row+p := by
  simp only [retire,guard,bind,Option.bind_eq_some_iff,beq_iff_eq,if_true,
    Nat.zero_ne_one,if_false] at h
  obtain ⟨_,_,x,hx,_,_,_,_,q,read,_,same,_⟩ := h
  split at same
  · exact ⟨x,hx,q,read,by assumption⟩
  · contradiction

theorem rocketLoad {f z : Frame} {pc inst addr size response wa value : Nat}
    (h : rocket f pc inst 1 1 addr size response wa value = some z)
    (nz : inst / 128 % 32 ≠ 0) :
    response = 1 ∧ f.writes = 1 ∧ wa + inst / 128 % 32 = 31 ∧ f.hw.port = some (wa,value) := by
  simp only [rocket,guard,bind,Option.bind_eq_some_iff,beq_iff_eq,if_true,if_neg nz] at h
  obtain ⟨_,resp,_,_,_,_,_,rf,_⟩ := h
  split at resp <;> try contradiction
  split at rf <;> try contradiction
  rename_i ready enabled
  simp only [Bool.and_eq_true,beq_iff_eq] at ready enabled
  exact ⟨ready.2,enabled.1.1,enabled.1.2,enabled.2⟩

theorem rocketStore {f z : Frame} {pc inst addr size response wa value : Nat}
    (h : rocket f pc inst 0 1 addr size response wa value = some z) :
    ∃ v, f.state.prev = some (pc,v) ∧
      publish {f with writes := 0} 0 pc inst 0 value 0 1 addr size v = some z := by
  simp only [rocket,guard,bind,Option.bind_eq_some_iff,beq_iff_eq,if_true,
    Nat.zero_ne_one,if_false, Bool.and_eq_true, true_and] at h
  obtain ⟨_,_,_,_,_,_,_,_,⟨p,v⟩,prev,_,same,delivered⟩ := h
  split at same
  · rename_i hpc
    change p = pc at hpc
    subst p
    obtain ⟨w,hw,out⟩ := delivered
    change some v = some w at hw
    exact ⟨v,prev,Option.some.inj hw ▸ out⟩
  · contradiction

-- A write on W0 cannot be satisfied by a producer at another clock.
-- This result covers any two successive accepted LSU transitions.
theorem delivered {c we we' : Nat} {a b p d q : Bus} {t : Delivery}
    (first : stage (c+1) a b we = some p)
    (second : stage (c+2) p d we' = some q)
    (out : q.write = some t) :
    a.incoming = some t.input ∧ b.output = some (t.owner,t.dst,t.input.value) ∧
      t.cycle = c ∧ we' % 2 = 1 := by
  obtain ⟨due,enabled⟩ := physical second out
  obtain ⟨input,reg,time⟩ := producer first due
  exact ⟨input,reg,by simpa using time,enabled⟩

-- Looking up by the low five bits is sufficient for the array read,
-- but is insufficient for attribution across LDQ wrap.
theorem attribution {f : Frame} {row port rd value : Nat} {t : Delivery}
    (head : f.head = some row) (accepted : receipt f port rd value = some t) :
    ∃ x : Entry, f.state.rob[4*row+port]! = some x ∧ x.dst < 100 ∧
      f.state.source[x.dst]! = some t ∧ t.owner = 4*row+port ∧ t.dst = x.dst ∧
      t.input.ptr = x.li ∧ t.input.value = value ∧ x.born < t.cycle ∧ t.cycle+2 < f.state.cycle := by
  simp only [receipt,head,guard,bind,Option.bind_eq_some_iff] at accepted
  obtain ⟨x,hx,_,rng,u,src,_,ok,eq⟩ := accepted
  cases eq
  split at rng <;> try contradiction
  split at ok <;> try contradiction
  rename_i range matchAll
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at matchAll
  exact ⟨x,hx,range,src,matchAll.1.1.1.1.1,matchAll.1.1.1.1.2,matchAll.1.1.1.2,
    matchAll.1.1.2,matchAll.1.2,matchAll.2⟩

#print axioms delivered
#print axioms attribution

-- Corrupt a named input, keeping all observed outputs unchanged.
def damage (log : String) (enable field bit : Nat) : String :=
  String.intercalate "\n" ((log.splitOn "\n").map fun row =>
    let parts := row.splitOn " "
    if parts[0]? == some "C" && parts[enable]? != some "0" then
      let n := (parts[field]?.getD "").toNat?.getD 0
      String.intercalate " " (parts.set field (toString (n ^^^ 2^bit)))
    else row)

def changePin (log : String) (field : Nat) := damage log 2 field 0

end SailBridge.ClockReplay
