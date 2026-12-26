module

public import Gsqg.Plane.Core.General.Basic
public import Gsqg.Plane.Exterior.Basic

/-!
# Exterior data in a moving frame

The same plateau and slope assumptions suffice with no parity condition.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Exterior.General

structure Ready (α R ε : ℝ) (g : Data) : Prop where
  plateau : ∀ z : E, ‖z‖ ≤ 5 * R → g z = g 0
  small : ∃ m l : ℝ, 0 < m ∧ 0 < l ∧
    (∀ z : E, |g z - g 0| ≤ m) ∧
    (∀ z : E, ‖fderiv ℝ (g : E → ℝ) z‖ ≤ l) ∧
    m ^ (1 - α) * l ^ α ≤ ε

theorem of_symmetric {α R ε : ℝ} {g : Data} (h : Exterior.Ready α R ε g) :
    Ready α R ε g := ⟨h.plateau,h.small⟩

def Transfer (α C : ℝ) : Prop :=
  ∀ A : Core.General.Bundle α C, ∃ R₁ ε : ℝ, 0 < R₁ ∧ 0 < ε ∧
    ∀ R : ℝ, R₁ ≤ R → ∀ G₁ G₂ : A.X → Data,
      Continuous G₁ → Continuous G₂ →
      (∀ x, Ready α R ε (G₁ x)) → (∀ x, Ready α R ε (G₂ x)) →
      ∃ x, ¬ ExistsThrough α (A.f x + G₁ x + G₂ x) A.T

end Gsqg.Plane.Exterior.General
