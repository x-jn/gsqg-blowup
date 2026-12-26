module

public import Gsqg.Plane.Exterior.Basic
public import Gsqg.Plane.Core.Basic

/-!
# From a planar core to a family with exterior data
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Exterior

/-- The two exterior components may depend on the same trial parameter.
The choice of thresholds precedes both choices of exterior data. -/
def Transfer (α C : ℝ) : Prop :=
  ∀ A : Core.EvenCore α C, ∃ R₁ ε : ℝ, 0 < R₁ ∧ 0 < ε ∧
    ∀ R : ℝ, R₁ ≤ R → ∀ G₁ G₂ : A.X → Data,
      Continuous G₁ → Continuous G₂ →
      (∀ x, Ready α R ε (G₁ x)) → (∀ x, Ready α R ε (G₂ x)) →
      ∃ x, ¬ ExistsThrough α (A.f x + G₁ x + G₂ x) A.T

end Gsqg.Plane.Exterior
