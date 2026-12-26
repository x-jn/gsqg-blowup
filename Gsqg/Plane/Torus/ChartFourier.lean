module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Gsqg.TorusKernel
public import Gsqg.Plane.Exterior.Coordinates
public import Gsqg.Plane.Exterior.TimeMeasure
public import Gsqg.Plane.SobolevScale

/-!
# Fourier coefficients of a compact profile in a single torus chart

The torus has angular periods 2π. The square of the physical length
is the area factor and the reciprocal of the area of the cell is the
normalization in the torus coefficient.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory Metric
open scoped Real FourierTransform RealInnerProductSpace

namespace Gsqg.Plane.Torus
open Local

variable {S δ : ℝ} {q : Data} {b : Field}

private theorem chart_phase (x : Point) (k : Mode) :
    ⟪L x, L ((k.1 : ℝ), (k.2 : ℝ))⟫ = (k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, L_zero, L_one, mul_comm]

/-- The exact single-chart formula, including the zero mode. -/
theorem chart_fourier_eq (hS : 0 < S) (hd : 0 < δ) (hb : δ * S < 1)
    (hq : ∀ y : E, S < ‖y‖ → q y = 0)
    (hc : ∀ x ∈ cell, b x = q (δ⁻¹ • L x)) (k : Mode) :
    Gsqg.fourier b k = ((2 * π) ^ 2)⁻¹ •
      (δ ^ 2 • Plane.fourier q (δ • L ((k.1 : ℝ), (k.2 : ℝ)))) := by
  let ξ := L ((k.1 : ℝ), (k.2 : ℝ))
  let Q := Spatial.concentrate 1 hd q
  have hscale : Plane.fourier Q ξ = δ ^ 2 • Plane.fourier q (δ • ξ) := by
    simpa only [one_mul] using fourier_rescale hd (Spatial.concentrate_apply 1 hd q) ξ
  have he (x : Point) : Q (L x) = q (δ⁻¹ • L x) := by
    simp only [Q, Spatial.concentrate_apply, one_mul]
  let H : E → ℂ := fun y =>
    Complex.exp (↑(-2 * π * ⟪y, (2 * π)⁻¹ • ξ⟫) * Complex.I) • complexify Q y
  have hQ : (∫ x : Point, H (L x)) = Plane.fourier Q ξ := by
    rw [Plane.fourier, SchwartzMap.fourier_coe, Real.fourier_eq']
    exact Exterior.measurePreserving_L.integral_comp L.toHomeomorph.measurableEmbedding H
  have hout : ∀ x ∉ cell, H (L x) = 0 := by
    intro x hx
    rw [TorusKernel.cell_eq, mem_closedBall_zero_iff, not_le] at hx
    have hr : δ * S ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hd hS, hb⟩
    have hn : S < ‖δ⁻¹ • L x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ hd]
      have hp : (1:ℝ) < π := by linarith [Real.pi_gt_three]
      exact (hr.2.trans hp).trans (hx.trans_le (Exterior.norm_L_lower x))
    change Complex.exp (↑(-2 * π * ⟪L x, (2 * π)⁻¹ • ξ⟫) * Complex.I) • (Q (L x) : ℂ) = 0
    rw [he, hq _ hn, Complex.ofReal_zero, smul_zero]
  rw [Gsqg.fourier, ← hscale, ← hQ, ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change (b x : ℂ) * Complex.exp (-Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ)) =
    Complex.exp (↑(-2 * π * ⟪L x, (2 * π)⁻¹ • ξ⟫) * Complex.I) • (Q (L x) : ℂ)
  rw [hc _ hx, he, smul_eq_mul, real_inner_smul_right,
    show -2 * π * ((2 * π)⁻¹ * ⟪L x,ξ⟫) = -⟪L x,ξ⟫ by field_simp [Real.pi_ne_zero],
    Complex.ofReal_neg, show ⟪L x,ξ⟫ = _ from chart_phase x k]
  have hI (a : ℂ) : -Complex.I * a = -a * Complex.I := by ring
  rw [hI, mul_comm]

theorem chart_fourier (hS : 0 < S) (hd : 0 < δ) (hb : δ * S < 1)
    (hq : ∀ y : E, S < ‖y‖ → q y = 0)
    (hc : ∀ x ∈ cell, b x = q (δ⁻¹ • L x)) (k : Mode)
    (hz : Plane.fourier q (δ • L ((k.1 : ℝ), (k.2 : ℝ))) = 0) :
    Gsqg.fourier b k = 0 := by
  rw [chart_fourier_eq hS hd hb hq hc, hz, smul_zero, smul_zero]

end Gsqg.Plane.Torus
