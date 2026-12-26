module

public import Gsqg.Plane.Recovery.TimeMotion

/-!
# The single-wave estimate for a symmetric flow

The radius may vary without a temporal modulus. Only the pointwise plateau
and the pointwise velocity bound on its complement are used.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set MeasureTheory

theorem single {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S B R : ℝ} {r : ℝ → ℝ} {Φ Ψ u : Velocity} {f : Field},
      Core.Flow S u Φ Ψ → 0 ≤ B → 0 ≤ R →
      (∀ t ∈ Icc 0 S, 0 < r t ∧ r t ^ (-α) ≤ R) →
      Continuous f → HasCompactSupport f → (∀ z, f z ∈ Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc 0 S, ∀ z, Kernel.radius z < 2*r t → f (Ψ t z) = 1) →
      (∀ t ∈ Icc 0 S, ∀ z, r t ≤ Kernel.radius z → ‖u t z‖ ≤ B * ‖z‖) →
      ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S,
        ‖fderiv ℝ (Local.K α (f ∘ Ψ t)) 0 - fderiv ℝ (Local.K α (f ∘ Ψ s)) 0‖ ≤
          C * B * R * |t-s| := by
  obtain ⟨C, hC, bound⟩ := single_motion ha hu
  refine ⟨C, hC, ?_⟩
  intro S B R r Φ Ψ u f flow
  exact bound (r := r) (f := f) flow.toMotion

end Gsqg.Plane.Recovery.Time
