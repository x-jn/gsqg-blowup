module

public import Gsqg.Plane.Statement

/-!
# Initial conditions on a transported exterior component

We retain the actual Schwartz function as datum. Its plateau value can be
subtracted in velocity increments. The amplitude and derivative upper bounds
are chosen separately for each component.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Exterior

/-- Exterior data at radius `R`, with a small bound on the velocity gradient.
All distances and derivative norms in this definition are Euclidean. -/
structure Ready (α R ε : ℝ) (g : Data) : Prop where
  even : Central g
  plateau : ∀ z : E, ‖z‖ ≤ 5 * R → g z = g 0
  small : ∃ m l : ℝ, 0 < m ∧ 0 < l ∧
    (∀ z : E, |g z - g 0| ≤ m) ∧
    (∀ z : E, ‖fderiv ℝ (g : E → ℝ) z‖ ≤ l) ∧
    m ^ (1 - α) * l ^ α ≤ ε

end Gsqg.Plane.Exterior
