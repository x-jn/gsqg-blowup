module

public import Gsqg.HeatKernel
public import Gsqg.HeatPotential
public import Gsqg.Shear
public import Gsqg.Parseval
public import Gsqg.Uniqueness
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Uniform velocity bound from the heat representation

For the multiplier in in:eq, estimate each component separately. At short
times, differentiation of the planar heat kernel costs at most 2 / √t in
L¹, with no loss depending on the size of the datum's derivatives. At long
times, the nonconstant modes decay exponentially. These estimates give the
operator bound needed by ou:local without a pointwise Green function expansion.
-/

noncomputable section

open MeasureTheory Set Filter Real
open scoped Real ContDiff
namespace Gsqg.HeatBound

open HeatKernel Synthesis

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α t : ℝ} {f : Field} {v : Point}

/-- We need the two directions (0,−1) and (1,0) of the rotated gradient. -/
def UnitDirection (v : Point) : Prop := |v.1| + |v.2| ≤ 1

def heatD (t : ℝ) (v z : Point) : ℝ :=
  (-(z.1 * v.1 + z.2 * v.2) / (2*t)) * heat t z

theorem heat_nonneg (ht : 0 < t) (z : Point) : 0 ≤ heat t z := by unfold heat; positivity

theorem heat_derivative (ht : 0 < t) (z v : Point) :
    HasLineDerivAt ℝ (heat t) (heatD t v z) z v := by
  have hx : HasDerivAt (fun r : ℝ => z.1 + r * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add z.1
  have hy : HasDerivAt (fun r : ℝ => z.2 + r * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add z.2
  have h := (((((hx.pow 2).add (hy.pow 2)).div_const (4*t)).neg).exp).const_mul ((4*π*t)⁻¹)
  simp only [HasLineDerivAt, heatD, heat, radius_sq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  convert h using 1
  simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, add_zero]
  field_simp
  ring

theorem dot_le (hv : UnitDirection v) (z : Point) :
    |z.1 * v.1 + z.2 * v.2| ≤ Kernel.radius z := by
  have hx : |z.1| ≤ Kernel.radius z := by
    simpa only [Real.sqrt_sq_eq_abs] using!
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg z.2) :
        z.1 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2)
  have hy : |z.2| ≤ Kernel.radius z := by
    simpa only [Real.sqrt_sq_eq_abs] using!
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg z.1) :
        z.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right ((abs_nonneg _).trans hx) hv

theorem heatD_le (ht : 0 < t) (hv : UnitDirection v) (z : Point) :
    ‖heatD t v z‖ ≤ 2 / √t * heat (2*t) z := by
  let r := Kernel.radius z
  let a := r ^ 2 / (8*t)
  have hs := Real.sqrt_pos.mpr ht
  have hs' := Real.sq_sqrt ht.le
  have h : r ≤ 2 * √t * exp a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp a) (by positivity))
    unfold a
    field_simp
    nlinarith [mul_nonneg hs.le (sq_nonneg (r - 4 * √t))]
  have he : exp (-(Kernel.radius z ^ 2 / (4*t))) = exp (-a) * exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    unfold a r
    ring
  rw [heatD, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2*t),
    abs_of_nonneg (heat_nonneg ht z)]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right ((dot_le hv z).trans h) (by positivity))
    (heat_nonneg ht z)).trans ?_
  rw [heat, heat, he, show 4 * (2*t) = 8*t by ring,
    show Kernel.radius z ^ 2 / (8*t) = a by rfl, Real.exp_neg]
  field_simp
  nlinarith

theorem heatD_integrable (ht : 0 < t) (hv : UnitDirection v) :
    Integrable (heatD t v) ∧ (∫ z, ‖heatD t v z‖) ≤ 2 / √t := by
  have hh := heat_mass (show 0 < 2*t by positivity)
  have hi : Integrable (heatD t v) := by
    apply (hh.1.const_mul (2/√t)).mono' _ (Eventually.of_forall (heatD_le ht hv))
    exact (show Continuous (heatD t v) by
      unfold heatD heat Kernel.radius
      fun_prop).aestronglyMeasurable
  refine ⟨hi, (integral_mono hi.norm (hh.1.const_mul (2/√t)) (heatD_le ht hv)).trans_eq ?_⟩
  rw [integral_const_mul, hh.2, mul_one]

theorem phase_derivative (k : Mode) (z v : Point) :
    HasLineDerivAt ℝ (Shift.phase k)
      (-(↑(Constant.angle k v) * Complex.I) * Shift.phase k z) z v := by
  have h := ((Constant.angle k).hasFDerivAt (x := z)).hasLineDerivAt v
  unfold HasLineDerivAt at h ⊢
  simp_rw [Constant.phase_neg]
  have hp := (h.ofReal_comp.neg.mul_const Complex.I).cexp
  simp only [Pi.neg_apply, zero_smul, add_zero, mul_neg, mul_comm] at hp ⊢
  exact hp

theorem heatD_transform (ht : 0 < t) (hv : UnitDirection v) (k : Mode) :
    (∫ z, (heatD t v z : ℂ) * Shift.phase k z) =
      (↑(Constant.angle k v) * Complex.I) * (exp (-(energy k * t)) : ℂ) := by
  let b := -(↑(Constant.angle k v) * Complex.I)
  have hi : Integrable (fun z => (heatD t v z : ℂ) * Shift.phase k z) := by
    have hh := (heatD_integrable ht hv).1
    apply hh.norm.mono'
      (hh.ofReal.aestronglyMeasurable.mul (Shift.continuous_phase k).aestronglyMeasurable)
    exact Eventually.of_forall (fun z => by simp [phase_norm])
  have hj : Integrable (fun z => (heat t z : ℂ) * (b * Shift.phase k z)) := by
    simp_rw [mul_left_comm _ b]
    exact (heat_transform ht k).1.const_mul b
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun z => (heat t z : ℂ))
    (g := Shift.phase k) (f' := fun z => (heatD t v z : ℂ))
    (g' := fun z => b * Shift.phase k z) (v := v) (μ := volume)
    hi hj (heat_transform ht k).1
    (fun z _ => HasDerivAt.ofReal_comp (heat_derivative ht z v))
    (fun z _ => phase_derivative k z v)
  change (∫ z, (heat t z : ℂ) * (b * Shift.phase k z)) = - _ at h
  simp_rw [mul_left_comm _ b] at h
  rw [integral_const_mul, (heat_transform ht k).2, show b = _ from rfl, neg_mul,
    neg_inj] at h
  exact h.symm

/-- A single angular derivative of a mode evaluated at x. -/
def modeD (f : Field) (v x : Point) (k : Mode) : ℂ :=
  (↑(Constant.angle k v) * Complex.I) * fourier f k * basis k x

def smoothed (f : Field) (v x : Point) (t : ℝ) : ℂ :=
  ∑' k, (response k t : ℂ) * modeD f v x k

theorem basis_sub (k : Mode) (x z : Point) :
    basis k (x-z) = basis k x * Shift.phase k z := by
  simp only [basis, Function.comp_apply, character, Constant.phase_neg,
    map_sub, Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

/-- Gaussian averaging on the plane of the actual periodic lift. -/
theorem smoothed_eq (ht : 0 < t) (hv : UnitDirection v)
    (hf : SmoothPeriodic f) (x : Point) :
    smoothed f v x t = ∫ z, (heatD t v z : ℂ) * f (x-z) := by
  let F := fun (k : Mode) (z : Point) =>
    (fourier f k * basis k x) * ((heatD t v z : ℂ) * Shift.phase k z)
  have hi (k : Mode) : Integrable (F k) := by
    apply Integrable.const_mul
    have hh := (heatD_integrable ht hv).1
    apply hh.norm.mono'
      (hh.ofReal.aestronglyMeasurable.mul (Shift.continuous_phase k).aestronglyMeasurable)
    exact Eventually.of_forall (fun z => by simp [phase_norm])
  have hnorm (k : Mode) (z : Point) : ‖F k z‖ = ‖fourier f k‖ * ‖heatD t v z‖ := by
    simp [F, basis_norm, phase_norm]
  have hsum : Summable fun k => ∫ z, ‖F k z‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact (moments hf).summable.mul_right _
  have hseries (z : Point) : (heatD t v z : ℂ) * f (x-z) = ∑' k, F k z := by
    have hf' : (f (x-z) : ℂ) = series (fourier f) (x-z) := by
      rw [← realSeries_eq (fourier_symmetric f), inversion hf]
    rw [hf', series, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [basis_sub]
    unfold F
    ring
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm hi hsum, smoothed]
  refine tsum_congr fun k => ?_
  rw [show F k = fun z =>
    (fourier f k * basis k x) * ((heatD t v z : ℂ) * Shift.phase k z) from rfl,
    integral_const_mul, heatD_transform ht hv]
  by_cases hk : k = 0
  · simp [hk, response, Constant.angle_apply]
  · rw [response, ite_eq_right hk, modeD]
    ring

variable {M : ℝ}

theorem smoothed_small (ht : 0 < t) (hv : UnitDirection v)
    (hf : SmoothPeriodic f) (hM : ∀ y, |f y| ≤ M) (x : Point) :
    ‖smoothed f v x t‖ ≤ 2 / √t * M := by
  rw [smoothed_eq ht hv hf]
  obtain ⟨hi,h⟩ := heatD_integrable ht hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h ((abs_nonneg _).trans (hM 0)))
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.norm.mul_const M)
  exact Eventually.of_forall fun z => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (f _)]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem fourier_bound (hM : ∀ y, |f y| ≤ M) (k : Mode) : ‖fourier f k‖ ≤ M := by
  refine (Decay.norm_fourier_le f k).trans ?_
  have hm : volume.real cell = (2 * π) ^ 2 := by
    rw [cell, Icc_prod_eq, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, Real.volume_real_Icc, max_eq_left
        (by linarith [Real.pi_pos])]
    ring
  rw [Decay.envelope]
  refine le_trans (mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg (f y))
      (integrableOn_const (C := M) (s := cell) (isCompact_Icc.measure_lt_top.ne))
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hM y)) (by positivity)) ?_
  rw [setIntegral_const, hm, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem angle_bound (hv : UnitDirection v) (k : Mode) :
    |Constant.angle k v| ≤ weight k := by
  have h : ‖v‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))).trans hv
  rw [← Real.norm_eq_abs]
  exact ((Constant.angle k).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans (angle_le k))

theorem modeD_bound (hv : UnitDirection v) (f : Field) (x : Point) (k : Mode) :
    ‖modeD f v x k‖ ≤ weight k * ‖fourier f k‖ := by
  simp only [modeD, norm_mul, basis_norm, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one]
  exact mul_le_mul_of_nonneg_right (angle_bound hv k) (norm_nonneg _)

theorem modeD_summable (hv : UnitDirection v) (hf : SmoothPeriodic f) (x : Point) :
    Summable (fun k => ‖modeD f v x k‖) := by
  refine (moments hf 1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [pow_one]
  exact modeD_bound hv f x k

end Gsqg.HeatBound
