module

public import Gsqg.Plane.Tests.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Dilation of Schwartz test corrections

An expansion of the support by a factor at least one contracts every
derivative in the uniform norm. The inverse dilation multiplies the
integral of the absolute value by the inverse square of that factor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Gsqg.Plane.Tests

variable {M : ℝ}

/-- Expand the spatial scale by a factor `M`, keeping the amplitude fixed. -/
def zoom (hM : 0 < M) : Data →L[ℝ] Data :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 M⁻¹ (inv_ne_zero hM.ne')))

theorem zoom_apply (hM : 0 < M) (u : Data) (x : E) :
    zoom hM u x = u (M⁻¹ • x) := rfl

theorem zoom_shrink (hM : 0 < M) (u : Data) :
    zoom hM (zoom (inv_pos.mpr hM) u) = u := by
  refine SchwartzMap.ext fun x => ?_
  rw [zoom_apply, zoom_apply, inv_inv, smul_inv_smul₀ hM.ne']

theorem zoom_jet_all (hM : 0 < M) (hl : 1 ≤ M) (u : Data) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (zoom hM u : E → ℝ) x‖ ≤ SchwartzMap.seminorm ℝ 0 i u := by
  let L : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 M⁻¹ (inv_ne_zero hM.ne'))
  have hop : ‖L.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    change ‖M⁻¹ • z‖ ≤ 1 * ‖z‖
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hl) (norm_nonneg _)
  have h := L.iteratedFDerivWithin_comp_right (u : E → ℝ) uniqueDiffOn_univ (mem_univ (L x)) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  change ‖iteratedFDeriv ℝ i ((u : E → ℝ) ∘ L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hop)).trans ?_
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ u i (L x)

theorem zoom_jet (hM : 0 < M) (hl : 1 ≤ M) (u : Data) (i : ℕ) (_hi : i ≤ 1) (x : E) :
    ‖iteratedFDeriv ℝ i (zoom hM u : E → ℝ) x‖ ≤ SchwartzMap.seminorm ℝ 0 i u :=
  zoom_jet_all hM hl u i x

theorem zoom_integral (hM : 0 < M) (u : Data) :
    (∫ x, ‖zoom (inv_pos.mpr hM) u x‖) = (M⁻¹)^2 * (∫ x, ‖u x‖) := by
  simpa only [zoom_apply, finrank_euclideanSpace_fin, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x : E => ‖u x‖) (inv_pos.mpr hM).le

end Gsqg.Plane.Tests
