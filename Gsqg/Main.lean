module

public import Gsqg.CommonFront
public import Gsqg.Local
public import Gsqg.Prescribe

@[expose] public section

/-!
# Finite maximal smooth lifetime for the generalized SQG equation

The two assignments are constructed before invoking the outer argument.
The latter returns an element of the original class, with no identification
of that element with the fixed point used in the contradiction.
-/

namespace Gsqg
open Filter

/-- The strengthened outer conclusion, including the common series witness. -/
theorem witnesses {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ b : ℝ in atTop, Outer.Witness α b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := co_hyp ha hu
  exact h

/-- Theorem 1.1, with all the additional properties on one datum. -/
theorem main : MainStatement := by
  intro α ha hu
  obtain ⟨b,h⟩ := (witnesses ha hu).exists
  exact h.drop

/-- The scaling assertion following Theorem 1.1. -/
theorem prescribed : PrescribedStatement := prescribed_iff_main.mpr main

end Gsqg
