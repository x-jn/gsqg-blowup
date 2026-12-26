module

public import Gsqg.Plane.Core.General.Zoom.Basic
public import Gsqg.Plane.Core.General.Space

/-!
# The normalized initial trial in the material frame

The fixed first wave scales once. Every later amplitude is restored,
and the auxiliary path coordinates remain unchanged.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General

variable {p : Plan} {a : StripSpace.Parameters} {q : Field} {C η T σ γ : ℝ}

theorem prefixField_zero (q : Field) (σ : ℝ) (x : Space p a) :
    prefixField q σ x 0 = scaledSeed a.α σ q := by
  funext z
  simp [prefixField, block]

theorem scaledSeed_trial (hσ : 0 < σ) (q : Field) (x : Space p a) :
    scaledSeed a.α σ (trial q σ x) = normalizedTrial q σ x := by
  funext z
  rw [scaledSeed, trial, normalizedTrial, Pi.add_apply, scaledSeed, inv_smul_smul₀ hσ.ne',
    mul_add, ← mul_assoc (σ ^ (-a.α)), Real.rpow_neg hσ.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hσ a.α).ne', one_mul]

/-- The two velocities and both motions reduce to the original conjugates. -/
def Family.zoomTrial (F : Family a.α C η T (trial q σ : Space p a → Field))
    (hσ : 0 < σ) (hu : σ ≤ 1) :
    Family a.α C η T (normalizedTrial q σ : Space p a → Field) where
  v x := Core.zoom σ (F.v x)
  V x := Core.zoom σ (F.V x)
  Φ x := Core.zoom σ (F.Φ x)
  Ψ x := Core.zoom σ (F.Ψ x)
  flow := (F.zoom hσ hu).flow
  fixed := (F.zoom hσ hu).fixed
  background := (F.zoom hσ hu).background
  law x t ht := by
    rw [← scaledSeed_trial hσ q x]
    exact (F.zoom hσ hu).law x t ht
  continuous_V := (F.zoom hσ hu).continuous_V
  continuous_Φ := (F.zoom hσ hu).continuous_Φ
  continuous_Ψ := (F.zoom hσ hu).continuous_Ψ
  continuous_DV := (F.zoom hσ hu).continuous_DV

theorem Family.observe_zero (F : Family a.α C η T (trial q σ : Space p a → Field))
    (hσ : 0 < σ) (hu : σ ≤ 1) (x : Space p a) :
    observe a.α (prefixField q σ x 0) ((F.zoomTrial hσ hu).Ψ x)
        ((F.zoomTrial hσ hu).V x) = observe a.α q (F.Ψ x) (F.V x) := by
  rw [prefixField_zero]
  exact observe_scaledSeed a.α hσ q (F.Ψ x) (F.V x)

/-- The first transported profile still has unit height before applying
its scalar amplitude. The radius is measured in units of σ. -/
theorem Family.first_plateau (F : Family a.α C η T (trial q σ : Space p a → Field))
    (hσ : 0 < σ) (hu : σ ≤ 1) (x : Space p a)
    (h : ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ 2 * γ → q (F.Ψ x t z) = 1) :
    ∀ t ∈ Icc 0 T, ∀ z, Kernel.radius z ≤ 2 * (γ / σ) →
      q (σ • (F.zoomTrial hσ hu).Ψ x t z) = 1 := by
  intro t ht z hz
  change q (σ • Core.zoom σ (F.Ψ x) t z) = 1
  rw [Core.zoom, smul_inv_smul₀ hσ.ne']
  apply h t ht
  rw [norm_smul_of_nonneg hσ.le, mul_comm]
  rw [← mul_div_assoc] at hz
  exact (le_div_iff₀ hσ).mp ((Kernel.norm_le_radius z).trans hz)

end Gsqg.Plane.Core.General
