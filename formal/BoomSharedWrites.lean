import BoomDevicesLink
import BoomManagerLink

/- Two arbitrary destination arrays with the same sampled inputs must
   end up identical. This uses the real install functions, so preserving
   the graph on its own result cannot mask an omitted state field. -/
namespace CIRCTSSA.SharedWrites
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def Agree (j : Nat) (p : Prop) (s t : Array Nat) :=
  s.size = t.size ∧ (p → s[j]? = t[j]?)

variable {j : Nat} {p q : Prop} {s t : Array Nat}

theorem put (i v : Nat) (h : Agree j p s t) :
    Agree j (p ∨ j = i) (s.setIfInBounds i v) (t.setIfInBounds i v) := by
  refine ⟨by simp [h.1], ?_⟩
  intro r
  rw [Array.getElem?_setIfInBounds,Array.getElem?_setIfInBounds,h.1]
  split
  · rfl
  · exact h.2 (r.resolve_right (Ne.symm (by assumption)))

theorem weaken (h : Agree j p s t) (r : q → p) : Agree j q s t := ⟨h.1,h.2 ∘ r⟩

theorem sweep {α : Type} (step : Array Nat → α → Array Nat) (hit : α → Prop)
    (one : ∀ x a b (r : Prop), Agree j r a b → Agree j (r ∨ hit x) (step a x) (step b x))
    (xs : List α) (h : Agree j p s t) :
    Agree j (p ∨ ∃ x ∈ xs, hit x) (xs.foldl step s) (xs.foldl step t) := by
  induction xs generalizing p s t with
  | nil => exact weaken h (by simp)
  | cons x xs ih =>
    apply weaken (ih (one x s t p h))
    rintro (hp | ⟨u,hu,e⟩)
    · exact .inl (.inl hp)
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inl (.inr e)
    exact .inr ⟨u,hu,e⟩

theorem channels (m : BoomBus.Registers) (r : BoomFabricSource.Registers)
    (h : Agree j p s t) :
    Agree j (p ∨ (1200 ≤ j ∧ j < 1224) ∨ (1225 ≤ j ∧ j < 1231))
      (BoomBus.install (BoomFabricSource.install s r) m)
      (BoomBus.install (BoomFabricSource.install t r) m) := by
  unfold BoomBus.install BoomFabricSource.install
  dsimp only
  apply weaken
  · repeat' apply put
    exact h
  · rintro (hp | interval)
    · simp [hp]
    omega

open BoomDevices in
theorem devices (hw : Bool) (v : Array Nat) (h : Agree j p s t) :
    Agree j (p ∨ j < 388 ∨ j = 1224) (install hw s v) (install hw t v) := by
  have contexts := sweep (saveContext v) (fun c => j = contextSlot c ∨ j = contextSlot c + 1)
    (by
      intro c a b r e
      unfold saveContext BoomDevices.put
      refine weaken (SharedWrites.put _ _ (SharedWrites.put _ _ e)) ?_
      simp [or_assoc]) (List.range 128) h
  have harts := sweep (saveHart v) (fun c => j = hartSlot c ∨ j = hartSlot c + 1)
    (by
      intro c a b r e
      unfold saveHart BoomDevices.put
      refine weaken (SharedWrites.put _ _ (SharedWrites.put _ _ e)) ?_
      simp [or_assoc]) (List.range 64) contexts
  unfold install BoomDevices.put
  dsimp only
  refine weaken (SharedWrites.put _ _ (SharedWrites.put _ _ (SharedWrites.put _ _
    (SharedWrites.put _ _ (SharedWrites.put _ _ harts))))) ?_
  have first (hj : j < 256) : ∃ c ∈ List.range 128, j = contextSlot c ∨ j = contextSlot c + 1 := by
    let k : Fin 128 := ⟨j/2,by omega⟩
    obtain ⟨lo,atK⟩ := coverage.1 k
    refine ⟨contextAt k,List.mem_range.mpr lo,?_⟩
    rw [atK]
    dsimp only [k]
    omega
  have second (lo : 256 ≤ j) (hi : j < 384) :
      ∃ c ∈ List.range 64, j = hartSlot c ∨ j = hartSlot c + 1 := by
    let k : Fin 64 := ⟨(j-256)/2,by omega⟩
    obtain ⟨l,atK⟩ := coverage.2 k
    refine ⟨hartAt k,List.mem_range.mpr l,?_⟩
    rw [atK]
    dsimp only [k]
    omega
  intro hj
  by_cases small : j < 256
  · have e := first small
    simp only [e,or_true,true_or]
  by_cases mid : j < 384
  · have e := second (by omega) mid
    simp only [e,or_true,true_or]
  rcases hj with hp | rest
  · simp [hp]
  omega

theorem manager (v : Array Nat) (h : Agree j p s t) :
    Agree j (p ∨ (388 ≤ j ∧ j < 1200)) (BoomManager.install v s BoomManager.program)
      (BoomManager.install v t BoomManager.program) := by
  refine weaken (sweep (fun a (x : BoomManager.Update) => a.setIfInBounds x.pos (x.next v))
    (fun x => j = x.pos) (fun _ _ _ _ e => put _ _ e) BoomManager.program h) ?_
  rintro (hp | ⟨lo,hi⟩)
  · exact .inl hp
  have hj : j ∈ BoomManager.program.map BoomManager.Update.pos := by
    rw [BoomManager.covered,List.mem_range']
    exact ⟨j-388,by omega,by omega⟩
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hj
  exact .inr ⟨x,hx,eq.symm⟩

def install (hw : Bool) (m : BoomBus.Registers) (r : BoomFabricSource.Registers)
    (dev fab s : Array Nat) :=
  BoomManager.install fab
    (BoomDevices.install hw (BoomBus.install (BoomFabricSource.install s r) m) dev)
    BoomManager.program

def Complete :=
  ∀ (hw : Bool) (m : BoomBus.Registers) (r : BoomFabricSource.Registers)
    (dev fab s t : Array Nat), s.size = 1231 → t.size = 1231 →
    install hw m r dev fab s = install hw m r dev fab t

theorem complete : Complete := by
  intro hw m r dev fab s t hs ht
  apply Array.ext_getElem?
  intro j
  have start : Agree j (1231 ≤ j) s t := by
    refine ⟨hs.trans ht.symm,?_⟩
    intro bound
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  exact (manager fab (devices hw dev (channels m r start))).2 (by omega)

end CIRCTSSA.SharedWrites
