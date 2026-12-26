module

public import Gsqg.Plane.Core.General.Basic
public import Gsqg.Plane.Seed.MotionTransport
public import Gsqg.FirstStretch

/-!
# First wave interface in a material frame

The first wave and its reference matrix are chosen before the flow.
The small additional velocity is the contribution of all later packets
transported by the same flow. No derivative bound on it is needed here.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace Gsqg.Plane.Core.General

open MovingFrame

/-- First wave, including the estimates used by the stretching argument. -/
structure PreparedSeed (α C η τ γ cA CA lo hi b ε : ℝ) where
  R : ℝ
  q : Field
  f : ℝ
  A : ℝ → Mat
  seed : Core.Seed R q
  frequency : f ∈ Icc lo hi
  valid : ∀ v Φ Ψ V w : Velocity, Core.Motion (b^40) v Φ Ψ → Background C η (b^40) V →
    (∀ t ∈ Icc 0 (b^40), ∀ z, ‖w t z‖ ≤ ε) →
    (∀ t ∈ Icc 0 (b^40), v t = relativeK α (q ∘ Ψ t) + V t + w t) →
    FirstStretch.Data cA CA f τ b A (observe α q Ψ V - A) ∧
    ∀ t ∈ Icc 0 (b^40), ∀ z : Point, ‖z‖ ≤ 2*γ → q (Ψ t z) = 1

/-- The threshold for the first scale may depend on the external-field
constant. The perturbation budget is chosen only after this scale. -/
def SeedStatement (α : ℝ) : Prop :=
  ∃ cA CA lo hi τ₀ γ : ℝ, 0 < cA ∧ cA ≤ CA ∧ 0 < lo ∧ lo ≤ hi ∧ 0 < τ₀ ∧
    0 < γ ∧ γ ≤ 1/16 ∧
    ∀ τ ∈ Ioc 0 τ₀, ∀ C : ℝ, 1 ≤ C → ∀ᶠ b : ℝ in atTop,
      ∃ η ε : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ε ∧
        Nonempty (PreparedSeed α C η τ γ cA CA lo hi b ε)

end Gsqg.Plane.Core.General
