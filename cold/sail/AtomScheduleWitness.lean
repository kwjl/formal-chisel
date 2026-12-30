import AtomSchedule

/-! Instantiate the online transition rules for a successful pair
using both hardware functions. This example uses synthetic pins. -/
namespace SailBridge.AtomSchedule.Witness
open AtomOrder
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def first : Event := ⟨0,0,0,0,3,.lr,0,0⟩
def second : Event := ⟨0,1,1,0,3,.sc,7,0⟩
def slot : Slots := fun _ _ => (0,3)
def owner (h _ : Nat) := h = 0
def idle : AtomCounter.Bus := ⟨0,0,0,0,0,0,0,0,0⟩
def read (boom : Bool) : Pins := fun h =>
  if h = 0 then
    if boom then ⟨0,0,0,1,1,0,0,0,0⟩ else ⟨0,0,0,0,1,1,1,0,1⟩
  else idle
def write (boom : Bool) : Pins := fun h =>
  if h = 0 then
    if boom then ⟨0,0,1,0,1,0,0,0,0⟩ else ⟨0,0,0,1,1,1,0,0,1⟩
  else idle

def start : File := fun _ => AtomCounter.initial

theorem acquire (boom : Bool) : Link (fun _ => boom) slot start (read boom) (some first) owner := by
  constructor
  · intro h
    unfold read
    split <;> cases boom <;> decide
  · intro h a _
    by_cases hz : h = 0
    · subst h
      exact ⟨first,rfl,rfl,rfl,by cases boom <;> decide,rfl⟩
    · simp [read,hz,idle,AtomCounter.accepted] at a
  · rintro f eq _
    cases eq
    cases boom <;> decide
  · intro e _ h
    exact absurd h (show ¬ AtomCounter.valid AtomCounter.initial by decide)
  · intro f eq _ _ _ h
    cases eq
    exact h.symm
  · intro e eq k
    cases eq
    contradiction

theorem release (boom : Bool) :
    Link (fun _ => boom) slot (tick (fun _ => boom) start (read boom))
      (write boom) (some second) owner := by
  constructor
  · intro h
    unfold write
    split <;> cases boom <;> decide
  · intro h _ lr
    cases boom <;> by_cases hz : h = 0 <;> simp [AtomCounter.lr,write,hz,idle] at lr
  · intro f eq _
    cases eq
    cases boom <;> decide
  · intro e _ live _ _ _
    by_cases hz : e.hart = 0
    · exact hz
    · unfold tick read at live
      rw [if_neg hz] at live
      exact False.elim ((show ¬ AtomCounter.valid
        (AtomCounter.step boom AtomCounter.initial idle).1 by cases boom <;> decide) live)
  · intro f eq _ _ _ h
    cases eq
    exact h.symm
  · intro e eq _
    cases eq
    unfold target; cases boom <;> decide

theorem pair (boom : Bool) :
    ∃ q m r, Path (fun _ => boom) slot (fun _ => 0) q m r [first,second] ∧ m 0 = 7 := by
  have init : Path (fun _ => boom) slot (fun _ => 0) start (fun _ => 0) (fun _ => 0) [] :=
    .reset _ (fun _ => (show ¬ AtomCounter.valid AtomCounter.initial by decide))
  have x := init.issue (acquire boom) (by decide) (by decide) (by decide) (by decide)
  have y := x.issue (release boom) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_,_,_,y,by decide⟩

end SailBridge.AtomSchedule.Witness
