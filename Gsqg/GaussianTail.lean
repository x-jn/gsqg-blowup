module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Horizontal Gaussian truncations in fr:setting

The second mean value theorem applied on one half of the symmetric interval
gives a bound independent of heat time and truncation radius. Near zero heat
time we instead use the total mass. The limiting Gaussian transform uses
angular frequency with no factor of 2π.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace Gsqg.GaussianTail

variable {κ ρ t : ℝ}

/-- The truncated horizontal cosine transform. -/
def J (κ ρ t : ℝ) : ℝ :=
  ∫ r in Icc (-ρ) ρ, exp (-(r^2)/(4*t)) * cos (κ*r)

theorem J_half (κ t : ℝ) (hρ : 0 ≤ ρ) :
    J κ ρ t = 2 * ∫ r in (0 : ℝ)..ρ, exp (-(r^2)/(4*t)) * cos (κ*r) := by
  let f (r : ℝ) := exp (-(r^2)/(4*t)) * cos (κ*r)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ r in -ρ..(0 : ℝ), f r) = ∫ r in (0 : ℝ)..ρ, f r := by
    simpa [f, mul_neg, cos_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := ρ) f).symm
  rw [J, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hρ),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-ρ) 0) (hf.intervalIntegrable 0 ρ), he, two_mul]

/-- The cancellation estimate is independent of the truncation radius. -/
theorem J_dirichlet (hκ : 0 < κ) (hρ : 0 ≤ ρ) (ht : 0 < t) :
    |J κ ρ t| ≤ 2 / κ := by
  have ha : AntitoneOn (fun r : ℝ => exp (-(r^2)/(4*t))) (Icc 0 ρ) := by
    intro r hr s _ hrs
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ hr.1 hrs 2)) (by positivity))
  have hg : Continuous (fun r => cos (κ*r)) := by fun_prop
  obtain ⟨ξ,_,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (f := fun r : ℝ => exp (-(r^2)/(4*t))) hρ (exp_pos _).le ha (hg.intervalIntegrable _ _)
  rw [J_half κ t hρ, he, intervalIntegral.integral_comp_mul_left cos hκ.ne',
    mul_zero, integral_cos, sin_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero,
    zero_div, exp_zero, one_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (inv_pos.mpr hκ), div_eq_mul_inv, ← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

theorem gaussian_mass (ht : 0 < t) :
    Integrable (fun r : ℝ => exp (-(r^2)/(4*t))) ∧
      (∫ r : ℝ, exp (-(r^2)/(4*t))) = √(4*π*t) := by
  have he (r : ℝ) : -(r^2)/(4*t) = -((4*t)⁻¹)*r^2 := by ring
  simp_rw [he]
  exact ⟨integrable_exp_neg_mul_sq (by positivity), by
    rw [integral_gaussian, div_inv_eq_mul, show π * (4*t) = 4*π*t by ring]⟩

theorem J_mass (κ ρ : ℝ) (ht : 0 < t) : |J κ ρ t| ≤ √(4*π*t) := by
  obtain ⟨hi,he⟩ := gaussian_mass ht
  rw [J, ← Real.norm_eq_abs, ← he]
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (ae_of_all _ (fun _ => (exp_pos _).le)))
  refine ae_of_all _ fun r => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

theorem J_bound (hκ : 0 < κ) (hρ : 0 ≤ ρ) (ht : 0 < t) :
    |J κ ρ t| ≤ min (2/κ) √(4*π*t) :=
  le_min (J_dirichlet hκ hρ ht) (J_mass κ ρ ht)

/-- The full complex transform, at any real angular frequency. -/
theorem integral_complex (κ : ℝ) (ht : 0 < t) :
    (∫ r : ℝ, Complex.exp (Complex.I * κ * r) * (exp (-(r^2)/(4*t)) : ℂ)) =
      ((√(4*π*t) * exp (-(κ^2)*t) : ℝ) : ℂ) := by
  let b : ℂ := ↑((4*t)⁻¹)
  have hb : 0 < b.re := by simp [b]; positivity
  have he (r : ℝ) : (exp (-(r^2)/(4*t)) : ℂ) = Complex.exp (-b * r^2) := by
    rw [Complex.ofReal_exp]
    congr 1
    unfold b
    push_cast
    ring
  simp_rw [he]
  rw [fourierIntegral_gaussian hb, Complex.ofReal_mul, sqrt_eq_rpow,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  congr 1
  · have hp : (π : ℂ) / b = (↑(4*π*t : ℝ) : ℂ) := by
      unfold b
      rw [Complex.ofReal_inv, div_inv_eq_mul, ← Complex.ofReal_mul]
      congr 1
      ring
    rw [hp]
    push_cast
    rfl
  · congr 1
    unfold b
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

theorem integrable_complex (κ : ℝ) (ht : 0 < t) :
    Integrable (fun r : ℝ => Complex.exp (Complex.I * κ * r) * (exp (-(r^2)/(4*t)) : ℂ)) := by
  by_contra h
  have he := integral_complex κ ht
  rw [integral_undef h] at he
  exact (Complex.ofReal_ne_zero.mpr (by positivity)) he.symm

theorem integral_cos (κ : ℝ) (ht : 0 < t) :
    (∫ r : ℝ, exp (-(r^2)/(4*t)) * cos (κ*r)) = √(4*π*t) * exp (-(κ^2)*t) := by
  have he := integral_re (integrable_complex κ ht)
  rw [integral_complex κ ht] at he
  simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_re, Complex.I_re, Complex.I_im,
    zero_mul, exp_zero, Complex.mul_im, one_mul, add_zero, zero_add,
    mul_comm (cos _) (exp _)] using he

theorem J_limit (κ : ℝ) (ht : 0 < t) :
    Tendsto (fun ρ => J κ ρ t) atTop (𝓝 (√(4*π*t) * exp (-(κ^2)*t))) := by
  have hi : Integrable (fun r : ℝ => exp (-(r^2)/(4*t)) * cos (κ*r)) := by
    by_contra h
    have he := integral_cos κ ht
    rw [integral_undef h] at he
    exact (show 0 < √(4*π*t) * exp (-(κ^2)*t) by positivity).ne he
  rw [← integral_cos κ ht]
  exact (aecover_Icc tendsto_neg_atTop_atBot tendsto_id).integral_tendsto_of_countably_generated hi

/-- Measurability in heat time for the final dominated convergence step. -/
theorem J_measurable (κ ρ : ℝ) : Measurable (J κ ρ) := by
  have hm : Measurable (fun p : ℝ × ℝ => exp (-(p.2^2)/(4*p.1)) * cos (κ*p.2)) := by
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (-ρ) ρ))).measurable

end Gsqg.GaussianTail
