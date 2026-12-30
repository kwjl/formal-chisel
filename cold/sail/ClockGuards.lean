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
       ∃ q : Access, f.loads[x.li]! = some q ∧ q.owner = 4*row+p ∧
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
  obtain ⟨_,resp,_,rf,_⟩ := h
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
  obtain ⟨_,_,_,_,⟨p,v⟩,prev,_,same,delivered⟩ := h
  split at same
  · rename_i hpc
    change p = pc at hpc
    subst p
    obtain ⟨w,hw,out⟩ := delivered
    change some v = some w at hw
    exact ⟨v,prev,Option.some.inj hw ▸ out⟩
  · contradiction

-- Corrupt a named input, leaving every output of that clock unchanged.
-- Only inject on cycles where there is a retirement to check.
def changePin (log : String) (field : Nat) : String :=
  String.intercalate "\n" ((log.splitOn "\n").map fun row =>
    let parts := row.splitOn " "
    if parts[0]? == some "C" && parts[2]? != some "0" then
      let n := (parts[field]?.getD "").toNat?.getD 0
      String.intercalate " " (parts.set field (toString (n ^^^ 1)))
    else row)

end SailBridge.ClockReplay
