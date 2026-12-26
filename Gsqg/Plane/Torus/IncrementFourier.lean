module

public import Gsqg.OperatorBound

/-!
# The periodic velocity as a heat integral on the positive half-line

Every surviving angular mode has squared frequency at least one. This gives
an exponential time majorant, including the differentiated Fourier series.
The spatial average of the Gaussian derivative is zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Real
open Gsqg.HeatBound Gsqg.HeatKernel Gsqg.Synthesis

namespace Gsqg.Plane.Torus

private theorem response_exp_le (k : Mode) {t : ℝ} (ht : 0 < t) :
    |response k t| ≤ exp (-t) := by
  by_cases hk : k = 0
  · simpa [hk, response] using (exp_pos (-t)).le
  rw [response, ite_eq_right hk, abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]
  exact le_mul_of_one_le_left ht.le (Decay.wavelength_lower hk)

/-- Component of the velocity associated with the direction `v`. For the
two coordinate directions of the rotated gradient, `d` is `west` or `north`. -/
theorem heatD_integral_series {α : ℝ} {f : Field} {v : Point}
    (_ha : 0 < α) (hu : α < 1) (hv : UnitDirection v) (hf : SmoothPeriodic f)
    (x : Point) {d : Mode → ℝ} (hd : ∀ k, d k = Constant.angle k v) :
    IntegrableOn (fun t : ℝ => t ^ (-α/2) * (∫ z : Point, heatD t v z * f (x-z))) (Ioi 0) ∧
    (Real.Gamma (1-α/2))⁻¹ *
      (∫ t in Ioi (0:ℝ), t ^ (-α/2) * (∫ z : Point, heatD t v z * f (x-z))) =
        realSeries (coeff α f d) x := by
  let F := fun (k : Mode) (t : ℝ) =>
    ((t ^ (-α/2) * response k t : ℝ) : ℂ) * modeD f v x k
  let A := fun t : ℝ => t ^ (-α/2) * exp (-t)
  let G := fun t : ℝ => t ^ (-α/2) * (∫ z : Point, heatD t v z * f (x-z))
  have hA : IntegrableOn A (Ioi 0) := by
    simpa only [one_mul, A] using (fractional_power hu zero_lt_one).1
  have hi (k : Mode) : IntegrableOn (F k) (Ioi (0:ℝ)) :=
    (symbol_eq hu k).1.integrable.ofReal.mul_const _
  have hb {t : ℝ} (ht : 0 < t) (k : Mode) :
      ‖F k t‖ ≤ A t * ‖modeD f v x k‖ := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht (-α/2))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (response_exp_le k ht) (Real.rpow_nonneg ht.le _))
      (norm_nonneg _)
  have hs : Summable fun k => ∫ t in Ioi (0:ℝ), ‖F k t‖ := by
    refine ((modeD_summable hv hf x).mul_left (∫ t in Ioi (0:ℝ), A t)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_)
    rw [← integral_mul_const]
    apply integral_mono_ae (hi k).integrable.norm (hA.integrable.mul_const _)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact hb ht k
  have hfg {t : ℝ} (ht : 0 < t) : (∑' k, F k t) = (G t : ℂ) := by
    have h : (∑' k, F k t) = (↑(t ^ (-α/2)) : ℂ) * smoothed f v x t := by
      simp only [F, Complex.ofReal_mul, mul_assoc, smoothed, tsum_mul_left]
    unfold G
    rw [h, smoothed_eq ht hv hf, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  have hint : IntegrableOn (fun t => ∑' k, F k t) (Ioi (0:ℝ)) := by
    have hm (k : Mode) : Measurable (F k) := by
      by_cases hk : k = 0
      · simp only [F, response, ite_eq_left hk]
        fun_prop
      · simp only [F, response, ite_eq_right hk]
        fun_prop
    refine (hA.integrable.mul_const (∑' k, ‖modeD f v x k‖)).mono'
      (Measurable.tsum hm).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact tsum_of_norm_bounded ((modeD_summable hv hf x).hasSum.mul_left (A t)) (hb ht)
  have hg : IntegrableOn (fun t => (G t : ℂ)) (Ioi (0:ℝ)) := by
    apply hint.congr_fun _ measurableSet_Ioi
    exact fun _ ht => hfg ht
  refine ⟨hg.integrable.re, ?_⟩
  have he (k : Mode) :
      coeff α f d k * basis k x = ((Real.Gamma (1-α/2))⁻¹ : ℝ) *
        (∫ t in Ioi (0:ℝ), F k t) := by
    unfold F
    rw [integral_mul_const, integral_complex_ofReal, coeff, hd k, ← (symbol_eq hu k).2,
      Complex.ofReal_mul, modeD]
    ring
  rw [realSeries, series]
  simp_rw [he]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hi hs,
    setIntegral_congr_fun measurableSet_Ioi (f := fun t => ∑' k, F k t)
      (g := fun t => (G t : ℂ)) (fun _ ht => hfg ht), integral_complex_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end Gsqg.Plane.Torus
