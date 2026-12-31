import Std.Tactic.BVDecide

/-! Canonical reset priority for the FPU input registers. The paired RTL
cones either gate writes with reset or put reset on the outer result mux. -/
namespace BoomCoreNormalize

theorem enable {α : Type} (r e : Bool) (z d q : α) :
    (bif (r || e) then (bif (r || (e ^^ true)) then z else d) else q) =
    (bif r then z else (bif e then d else q)) := by cases r <;> cases e <;> rfl

theorem bitEnable (r e v a : Bool) :
    (bif (r || e) then ((r ^^ true) && e && v) else a) =
    ((r ^^ true) && (bif e then v else a)) := by cases r <;> cases e <;> rfl

end BoomCoreNormalize
