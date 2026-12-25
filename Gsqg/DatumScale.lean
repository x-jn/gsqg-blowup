module

public import Gsqg.Spec
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

/-!
# Positive amplitude and time scaling

This proves the scaling assertion after `in:main` and the identity `co:scaling`.
We work directly with the two components of the gradient and with the
nonnegative integral. In particular the change of variables remains valid
at a finite maximal endpoint where the integral is infinite.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Gsqg.DatumScale

variable {a : ℝ} {f : Field}

theorem mean_smul (a : ℝ) (f : Field) : mean (a • f) = a * mean f := by
  simp only [mean, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  exact mul_left_comm _ _ _

/-- Positive amplitude scaling preserves all the requirements on the *same*
datum, including the strict inequalities away from every lift of the origin. -/
theorem datum (ha : 0 < a) (h : Datum f) : Datum (a • f) where
  regular := ⟨h.regular.1.const_smul a,
    fun x k => by simp only [Pi.smul_apply, h.regular.2 x k]⟩
  mean_zero := by rw [mean_smul, h.mean_zero, mul_zero]
  even x := by simp only [Pi.smul_apply, h.even x]
  strict x hx := mul_lt_mul_of_pos_left (h.strict x hx) ha
  flat n hn := by
    have hf : ContDiffAt ℝ n f 0 := (h.regular.1.of_le (by simp)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply hf, h.flat n hn, smul_zero]

theorem gradSize_smul (ha : 0 ≤ a) (f : Field) (x : Point) :
    gradSize (a • f) x = a * gradSize f x := by
  have he (v : Point) : fderiv ℝ (a • f) x v = a * fderiv ℝ f x v := by
    rw [fderiv_const_smul_field]
    rfl
  simp only [gradSize, he, mul_pow]
  rw [← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem gradSup_smul (ha : 0 ≤ a) (f : Field) :
    gradSup (a • f) = ENNReal.ofReal a * gradSup f := by
  simp only [gradSup, gradSize_smul ha, ENNReal.ofReal_mul ha, ENNReal.mul_iSup]

/-- Change of variables for the half-open time interval. The time map is
a measurable equivalence, so this equality holds for every nonnegative
extended-valued integrand, without a measurability or finiteness premise. -/
theorem lintegral_scale (ha : 0 < a) (g : ℝ → ℝ≥0∞) (T : ℝ) :
    (∫⁻ t in Ico 0 (T / a), ENNReal.ofReal a * g (a * t)) = ∫⁻ s in Ico 0 T, g s := by
  have h := Real.smul_map_volume_mul_left ha.ne'
  rw [abs_of_pos ha] at h
  conv_rhs => rw [← h]
  rw [setLIntegral_smul_measure, smul_eq_mul, Measure.restrict_map
    (measurable_const_mul a) measurableSet_Ico, preimage_const_mul_Ico₀ 0 T ha, zero_div,
    (measurableEmbedding_mulLeft₀ ha.ne').lintegral_map,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The equality of the two gradient integrals in `co:scaling`. -/
theorem gradIntegral_scale (ha : 0 < a) (θ : Path) (T : ℝ) :
    (∫⁻ t in Ico 0 (T / a), gradSup (a • θ (a * t))) =
      ∫⁻ s in Ico 0 T, gradSup (θ s) := by
  simp only [gradSup_smul ha.le]
  exact lintegral_scale ha (fun s => gradSup (θ s)) T

theorem diverges_iff (ha : 0 < a) (θ : Path) (T : ℝ) :
    Diverges (fun t => a • θ (a * t)) (T / a) ↔ Diverges θ T := by
  unfold Diverges
  rw [gradIntegral_scale ha]

/-- Pushforward identity for the closed intervals used for truncation. -/
theorem volume_scale (ha : 0 < a) (b : ℝ) :
    ENNReal.ofReal a • (volume.restrict (Icc 0 (b / a))).map (a * ·) =
      volume.restrict (Icc 0 b) := by
  have h := Real.smul_map_volume_mul_left ha.ne'
  rw [abs_of_pos ha] at h
  conv_rhs => rw [← h]
  rw [Measure.restrict_smul, Measure.restrict_map (measurable_const_mul a)
    measurableSet_Icc, preimage_const_mul_Icc₀ 0 b ha, zero_div]

theorem gradReal_smul (ha : 0 ≤ a) (f : Field) :
    (gradSup (a • f)).toReal = a * (gradSup f).toReal := by
  rw [gradSup_smul ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]

/-- Integrability on every closed truncation is preserved in both directions. -/
theorem gradReal_integrableOn_iff (ha : 0 < a) (θ : Path) (b : ℝ) :
    IntegrableOn (fun t => (gradSup (a • θ (a * t))).toReal) (Icc 0 (b / a)) ↔
      IntegrableOn (fun s => (gradSup (θ s)).toReal) (Icc 0 b) := by
  simp only [IntegrableOn, gradReal_smul ha.le]
  rw [← volume_scale ha b, integrable_smul_measure (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top, (measurableEmbedding_mulLeft₀ ha.ne').integrable_map_iff]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ha.ne') _

/-- The real-valued version of the gradient equality in `co:scaling`.
The preceding lemma handles integrability separately. Divergence itself is
expressed by `diverges_iff` and does not use a totalized real integral. -/
theorem gradReal_integral_scale (ha : 0 < a) (θ : Path) (b : ℝ) :
    (∫ t in Icc 0 (b / a), (gradSup (a • θ (a * t))).toReal) =
      ∫ s in Icc 0 b, (gradSup (θ s)).toReal := by
  simp only [gradReal_smul ha.le]
  rw [← volume_scale ha b, integral_smul_measure, ENNReal.toReal_ofReal ha.le,
    (measurableEmbedding_mulLeft₀ ha.ne').integral_map, smul_eq_mul, integral_const_mul]

end Gsqg.DatumScale
