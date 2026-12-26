module

public import Gsqg.FirstStretch
public import Gsqg.StripMatrix
public import Gsqg.Projection
public import Gsqg.Scales

/-!
# Entry errors on the next scale

The previous-scale estimate is strictly stronger than the tolerance
required in the stretching step. One first-scale threshold suffices
simultaneously for all later indices.
-/

@[expose] public section
noncomputable section

open Set Filter Real
namespace Gsqg.Plane.Recovery.ComparisonData

open MovingFrame Scales

def Caps (α b : ℝ) : Prop :=
  ∀ n : ℕ, 2 * exp (-(α^2 / 200) * (L b n) ^ (1/2 : ℝ)) ≤
    FirstStretch.error (L b (n+1)) / 2

theorem eventually_caps {α : ℝ} (ha : 0 < α) :
    ∀ᶠ b : ℝ in atTop, Caps α b := by
  filter_upwards [all_strips (Projection.eventually_caps ha 0 0)] with b hb n
  refine (hb n).1.trans_eq ?_
  rw [FirstStretch.error,L_succ]
  ring

theorem box_of_entries {M N : Mat} {R : ℝ}
    (h : ∀ k l : Fin 2, |StripMatrix.entry M k l - StripMatrix.entry N k l| ≤ R) :
    FirstStretch.Box (M - N) R := by
  have h' (k l : Fin 2) : |StripMatrix.entry (M - N) k l| ≤ R := by
    have he : StripMatrix.entry (M - N) k l = StripMatrix.entry M k l - StripMatrix.entry N k l := by
      unfold StripMatrix.entry
      split <;> rfl
    rw [he]
    exact h k l
  constructor
  · simpa [Stretch.entries, StripMatrix.entry] using h' 0 0
  · simpa [Stretch.entries, StripMatrix.entry] using h' 0 1
  · simpa [Stretch.entries, StripMatrix.entry] using h' 1 0
  · simpa [Stretch.entries, StripMatrix.entry] using h' 1 1

end Gsqg.Plane.Recovery.ComparisonData
