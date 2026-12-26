module

public import Gsqg.Plane.Recovery.TimeKernel
public import Gsqg.Plane.Recovery.OldStrip

/-!
# The time rate of one transported wave

The radius may vary without a temporal modulus. Only the pointwise plateau
and the pointwise velocity bound on its complement are used.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set MeasureTheory

theorem single_motion {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S B R : ℝ} {r : ℝ → ℝ} {Φ Ψ u : Velocity} {f : Field},
      Core.Motion S u Φ Ψ → 0 ≤ B → 0 ≤ R →
      (∀ t ∈ Icc 0 S, 0 < r t ∧ r t ^ (-α) ≤ R) →
      Continuous f → HasCompactSupport f → (∀ z, f z ∈ Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc 0 S, ∀ z, Kernel.radius z < 2*r t → f (Ψ t z) = 1) →
      (∀ t ∈ Icc 0 S, ∀ z, r t ≤ Kernel.radius z → ‖u t z‖ ≤ B * ‖z‖) →
      ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S,
        ‖fderiv ℝ (Local.K α (f ∘ Ψ t)) 0 - fderiv ℝ (Local.K α (f ∘ Ψ s)) 0‖ ≤
          C * B * R * |t-s| := by
  obtain ⟨A, hA, hb, hd⟩ := matrix_kernel ha hu
  refine ⟨A * (1/2 : ℝ) ^ (-2-α) * (8/α), by positivity, ?_⟩
  intro S B R r Φ Ψ u f flow hB _ hr hf hc hrange hp hv
  apply integral_rate_motion ha hA.le (measurable_fderiv ℝ (HeatAnalytic.plane α))
    hb hd flow hB hr hf hrange hp hv
    (M := fun t => fderiv ℝ (Local.K α (f ∘ Ψ t)) 0)
  intro t ht
  exact Old.K_derivative ha hu (hr t ht).1
    (hf.comp (flow.homeomorph ht).symm.continuous)
    (hc.comp_homeomorph (flow.homeomorph ht).symm)
    (fun z => hrange (Ψ t z)) (hp t ht)

end Gsqg.Plane.Recovery.Time
