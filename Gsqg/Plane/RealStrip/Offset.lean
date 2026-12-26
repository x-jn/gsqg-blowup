module

public import Gsqg.GeneralInputs

@[expose] public section

/-! # Allowed sampling paths indexed by the preceding scale l -/

noncomputable section
namespace Gsqg.Plane.RealStrip

open Set StripTimes

abbrev Offset (T l : ℝ) :=
  {a : C(Icc (0:ℝ) T, Point) // (∀ t, ‖a t‖ ≤ epsilon l) ∧
    ∀ t u, ‖a t - a u‖ ≤ Real.sqrt (epsilon l) * |t.val-u.val|}

end Gsqg.Plane.RealStrip
