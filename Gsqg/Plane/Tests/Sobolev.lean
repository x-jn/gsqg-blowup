module

public import Gsqg.Plane.Tests.Dilation

/-!
# Sobolev cost of expansion

Expanding a profile in the physical plane contracts its frequencies.
Thus the H² cost is at most one power of the expansion factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace

namespace Gsqg.Plane.Tests

private theorem h2_formula (f : Data) :
    Integrable (fun ξ => ‖weighted 2 f ξ‖ ^ 2) ∧
      ‖hsMap 2 f‖ ^ 2 = ∫ ξ, ‖weighted 2 f ξ‖ ^ 2 := by
  let F := hsMap 2 f
  have he : (F : E → ℂ) =ᵐ[volume] weighted 2 f := hsMap_represents 2 f
  constructor
  · have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
    apply hi.congr
    filter_upwards [he] with ξ hξ
    rw [hξ]
  · change ‖F‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he] with ξ hξ
    rw [hξ,real_inner_self_eq_norm_sq]

variable {M : ℝ}

theorem zoom_weighted (hM : 0 < M) (hl : 1 ≤ M) (u : Data) (ξ : E) :
    ‖weighted 2 (zoom hM u) ξ‖ ≤ M^2 * ‖weighted 2 u (M • ξ)‖ := by
  have he : ∀ x, zoom hM u x = 1 * u (M⁻¹ • x) :=
    fun x => (zoom_apply hM u x).trans (one_mul _).symm
  have hξ : ‖ξ‖ ≤ ‖M • ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg hM.le]
    exact le_mul_of_one_le_left (norm_nonneg _) hl
  have hb : 1 + (2 * Real.pi * ‖ξ‖)^2 ≤ 1 + (2 * Real.pi * ‖M • ξ‖)^2 := by
    gcongr
  unfold weighted
  rw [fourier_cycles_rescale hM he, one_mul, div_self (two_ne_zero : (2:ℝ) ≠ 0),
    Real.rpow_one,Real.rpow_one,norm_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg M),
    Real.norm_of_nonneg (by positivity), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (sq_nonneg _)

theorem zoom_h2 (hM : 0 < M) (hl : 1 ≤ M) (u : Data) :
    ‖hsMap 2 (zoom hM u)‖ ≤ M * ‖hsMap 2 u‖ := by
  obtain ⟨hi,he⟩ := h2_formula u
  obtain ⟨hi',he'⟩ := h2_formula (zoom hM u)
  have h := (hi.comp_smul hM.ne').const_mul ((M^2)^2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he',mul_pow,he]
  refine (integral_mono hi' h (fun ξ => ?_)).trans_eq ?_
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (zoom_weighted hM hl u ξ) 2
  · rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
      (fun ξ : E => ‖weighted 2 u ξ‖ ^ 2) M (hR := hM.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
    field_simp

end Gsqg.Plane.Tests
