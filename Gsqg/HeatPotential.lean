module

public import Gsqg.HeatKernel
public import Gsqg.Velocity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Periodic Riesz potential

Lemma 6.2(a). This is the scalar potential prior to taking the rotated
gradient. On short times we integrate the centered, periodized heat kernel
in L¹. On long times we sum the time-integrated Fourier coefficients.
-/

noncomputable section
open MeasureTheory Set Real
open scoped Real ContDiff ComplexConjugate
namespace Gsqg.HeatPotential
open Gsqg.HeatKernel

variable {α : ℝ}

public abbrev normFactor : ℝ := ((2*π)^2)⁻¹
public abbrev timeMeasure := volume.restrict (Ioc (0:ℝ) 1)
public abbrev spaceMeasure := volume.restrict cell

/-- The time integrand of the centered short-time kernel. -/
def integrand (α t : ℝ) (z : Point) := t ^ (-α/2) * centered t z

def short (α : ℝ) (z : Point) := ∫ t in Ioc (0:ℝ) 1, integrand α t z

private theorem heat_measurable : Measurable (Function.uncurry torusHeat) := by
  unfold Function.uncurry torusHeat
  exact Measurable.tsum (fun j ↦ show Measurable
    (fun p : ℝ × Point ↦ heat p.1 (p.2 + lattice j)) by
      unfold heat Kernel.radius
      fun_prop)

private theorem torusHeat_nonneg {t : ℝ} (ht : 0 < t) (z : Point) : 0 ≤ torusHeat t z :=
  tsum_nonneg (fun _ ↦ by unfold heat; positivity)

private theorem time_integrable (h1 : α < 1) :
    Integrable (fun t : ℝ ↦ t ^ (-α/2)) timeMeasure := by
  rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  linarith

theorem integrable_short_product (h1 : α < 1) :
    Integrable (Function.uncurry (integrand α)) (timeMeasure.prod spaceMeasure) := by
  let H := fun p : ℝ × Point ↦ p.1 ^ (-α/2) * torusHeat p.1 p.2
  have hmi : Measurable H :=
    (measurable_fst.pow_const _).mul heat_measurable
  have hi : Integrable H (timeMeasure.prod spaceMeasure) := by
    rw [integrable_prod_iff hmi.aestronglyMeasurable]
    constructor
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact (torusHeat_mass ht.1).1.const_mul (t ^ (-α/2))
    · refine (time_integrable h1).congr ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      have he (z : Point) : ‖H (t,z)‖ = t ^ (-α/2) * torusHeat t z :=
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (torusHeat_nonneg ht.1 z))
      simp_rw [he]
      rw [integral_const_mul, (torusHeat_mass ht.1).2, mul_one]
  have hi' : Integrable (fun _ : Point ↦ normFactor) spaceMeasure :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hi'' := hi.sub ((time_integrable h1).mul_prod hi')
  refine hi''.congr (.of_forall fun p ↦ ?_)
  simp [Function.uncurry, H, integrand, centered, normFactor, mul_sub]

theorem short_integrable (h1 : α < 1) : IntegrableOn (short α) cell :=
  (integrable_short_product h1).integral_prod_right

theorem short_periodic (α : ℝ) : Periodic (short α) := by
  intro z j
  simp only [short, integrand, centered, torusHeat_periodic _ z j]

theorem short_fourier (h1 : α < 1) (k : Mode) :
    fourier (short α) k =
      normFactor • ((∫ t in Ioc (0:ℝ) 1, t ^ (-α/2) * response k t : ℝ) : ℂ) := by
  let F := fun t z ↦ (integrand α t z : ℂ) * Shift.phase k z
  have hi := integrable_short_product h1
  have hi' : Integrable (Function.uncurry F) (timeMeasure.prod spaceMeasure) := by
    refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
      ((Shift.continuous_phase k).comp continuous_snd).aestronglyMeasurable) ?_
    exact .of_forall fun p ↦ by simp [Function.uncurry, F, phase_norm]
  have he (t : ℝ) (ht : 0 < t) :
      (∫ z in cell, F t z) = ((t ^ (-α/2) * response k t : ℝ) : ℂ) := by
    have h := centered_fourier ht k
    change normFactor • (∫ z in cell, (centered t z : ℂ) * Shift.phase k z) =
      normFactor • (response k t : ℂ) at h
    have h' := (smul_right_injective ℂ (show normFactor ≠ 0 by unfold normFactor; positivity)) h
    unfold F integrand
    simp_rw [Complex.ofReal_mul, mul_assoc]
    rw [integral_const_mul, h']
  change normFactor • (∫ z in cell, ((∫ t in Ioc (0:ℝ) 1, integrand α t z : ℝ) : ℂ) *
    Shift.phase k z) = _
  simp_rw [← integral_complex_ofReal, ← integral_mul_const]
  change normFactor • (∫ z in cell, ∫ t in Ioc (0:ℝ) 1, F t z) = _
  rw [← integral_integral_swap hi']
  exact congrArg (fun v : ℂ ↦ normFactor • v)
    (setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ he t ht.1))

/-- Long-time coefficient. The constant mode is absent at all times. -/
def longCoeff (α : ℝ) (k : Mode) : ℂ :=
  normFactor • ((∫ t in Ioi (1:ℝ), t ^ (-α/2) * response k t : ℝ) : ℂ)

theorem longCoeff_symmetric (α : ℝ) : Synthesis.Symmetric (longCoeff α) := by
  intro k
  have he : energy (-k) = energy k := by simp [energy]
  simp only [longCoeff, Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp [response, he]

private theorem long_bound (hα : 0 < α) (h1 : α < 1) {k : Mode} (hk : k ≠ 0) :
    ‖longCoeff α k‖ ≤ normFactor * exp (-(energy k)) := by
  have hE : 1 ≤ energy k := Decay.wavelength_lower hk
  have he : -energy k < 0 := by linarith
  have hN : 0 ≤ normFactor := by unfold normFactor; positivity
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-α/2) * response k t) (Ioi 1) :=
    (symbol_eq h1 k).1.mono_set (Ioi_subset_Ioi zero_le_one)
  have hp : 0 ≤ ∫ t in Ioi (1:ℝ), t ^ (-α/2) * response k t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    rw [response, ite_eq_right hk]
    have : 0 < t := lt_trans zero_lt_one ht
    positivity
  rw [longCoeff, norm_smul, Real.norm_of_nonneg hN, Complex.norm_real, Real.norm_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hN
  refine (integral_mono_ae hi (integrableOn_exp_mul_Ioi he 1) ?_).trans ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [response, ite_eq_right hk, neg_mul]
    exact mul_le_of_le_one_left (exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos (mem_Ioi.mp ht).le (by linarith))
  · rw [integral_exp_mul_Ioi he, mul_one, neg_div_neg_eq]
    exact div_le_self (exp_pos _).le hE

/-- Exponential decay of the modes for t ≥ 1 gives absolute convergence
in every spatial derivative. -/
theorem long_moments (hα : 0 < α) (h1 : α < 1) : Synthesis.Moments (longCoeff α) := by
  intro n
  let m := n + 4
  have hN : 0 ≤ normFactor := by unfold normFactor; positivity
  refine Decay.summable_weighted_of_bound n (C := 3 ^ m * m.factorial * normFactor) ?_
  intro k
  by_cases hk : k = 0
  · simp [hk, longCoeff, response]
    positivity
  have hE : 1 ≤ energy k := Decay.wavelength_lower hk
  have hW : Decay.weight k ≤ 3 * energy k := by
    unfold Decay.weight
    unfold energy at *
    nlinarith [sq_nonneg (|(k.1 : ℝ)|-1), sq_nonneg (|(k.2 : ℝ)|-1),
      sq_abs (k.1 : ℝ), sq_abs (k.2 : ℝ)]
  have hpos : 0 ≤ energy k := zero_le_one.trans hE
  have hexp : energy k ^ m ≤ exp (energy k) * m.factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp (Real.pow_div_factorial_le_exp (energy k) hpos m)
  calc
    _ ≤ (3 * energy k) ^ m * (normFactor * exp (-energy k)) :=
      mul_le_mul (pow_le_pow_left₀ (Decay.weight_pos _).le hW m) (long_bound hα h1 hk)
        (norm_nonneg _) (by positivity)
    _ ≤ (3 ^ m * (exp (energy k) * m.factorial)) * (normFactor * exp (-energy k)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
        (by positivity)
    _ = _ := by
      rw [Real.exp_neg]
      field_simp

def long (α : ℝ) : Field := Synthesis.realSeries (longCoeff α)

theorem long_smooth (hα : 0 < α) (h1 : α < 1) : SmoothPeriodic (long α) :=
  ⟨Synthesis.realSeries_smooth (long_moments hα h1), Synthesis.realSeries_periodic _⟩

theorem long_fourier (hα : 0 < α) (h1 : α < 1) (k : Mode) :
    fourier (long α) k = longCoeff α k :=
  Synthesis.coefficient (longCoeff_symmetric α) (long_moments hα h1).summable k


/-- The normalized scalar potential kernel G𝕋. -/
def potential (α : ℝ) (z : Point) : ℝ :=
  (Gamma (1-α/2))⁻¹ * (short α z + long α z)

theorem potential_periodic (α : ℝ) : Periodic (potential α) := by
  intro x j
  simp only [potential, short_periodic α x j, long, Synthesis.realSeries_periodic _ x j]

private theorem long_integrable (hα : 0 < α) (h1 : α < 1) : IntegrableOn (long α) cell :=
  (long_smooth hα h1).1.continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem potential_integrable (hα : 0 < α) (h1 : α < 1) : IntegrableOn (potential α) cell :=
  ((short_integrable h1).add (long_integrable hα h1)).const_mul _

private theorem phase_integrable {f : Field} (hf : IntegrableOn f cell) (k : Mode) :
    IntegrableOn (fun z ↦ (f z : ℂ) * Shift.phase k z) cell := by
  refine hf.norm.mono' (hf.ofReal.aestronglyMeasurable.mul
    (Shift.continuous_phase k).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  simp [phase_norm]

theorem potential_fourier (hα : 0 < α) (h1 : α < 1) (k : Mode) :
    fourier (potential α) k = (((2*π)^2)⁻¹ : ℝ) • (symbol α k : ℂ) := by
  have he : fourier (potential α) k = (Gamma (1-α/2))⁻¹ •
      (fourier (short α) k + fourier (long α) k) := by
    change normFactor • (∫ z in cell, (potential α z : ℂ) * Shift.phase k z) =
      (Gamma (1-α/2))⁻¹ • (normFactor • (∫ z in cell, (short α z : ℂ) * Shift.phase k z) +
        normFactor • (∫ z in cell, (long α z : ℂ) * Shift.phase k z))
    simp_rw [potential, Complex.ofReal_mul, Complex.ofReal_add, mul_assoc, add_mul]
    rw [integral_const_mul, integral_add (phase_integrable (short_integrable h1) k)
      (phase_integrable (long_integrable hα h1) k)]
    simp only [Complex.real_smul]
    ring
  obtain ⟨hi,h⟩ := symbol_eq h1 k
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))] at h
  rw [he, short_fourier h1, long_fourier hα h1, longCoeff, ← h]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, normFactor]
  ring

theorem potential_zero_mean (hα : 0 < α) (h1 : α < 1) : mean (potential α) = 0 := by
  have h := potential_fourier hα h1 0
  simpa [FourierUnique.fourier_zero, symbol] using h


/-- Real-space convolution uses the ordinary area element, with no additional
volume factor in front of the integral. -/
def convolve (α : ℝ) (f : Field) (x : Point) : ℝ :=
  ∫ z in cell, potential α z * f (x-z)

private theorem basis_sub (k : Mode) (x z : Point) :
    Synthesis.basis k (x-z) = Synthesis.basis k x * Shift.phase k z := by
  simp only [Synthesis.basis, Function.comp_apply, Synthesis.character, Constant.phase_neg,
    map_sub, Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

theorem potential_transform (hα : 0 < α) (h1 : α < 1) (k : Mode) :
    (∫ z in cell, (potential α z : ℂ) * Shift.phase k z) = (symbol α k : ℂ) := by
  apply smul_right_injective ℂ (show normFactor ≠ 0 by unfold normFactor; positivity)
  exact potential_fourier hα h1 k

/-- Convolution with the centered potential realizes the exact fractional
Fourier multiplier, also on data of nonzero mean. -/
theorem potential_convolution (hα : 0 < α) (h1 : α < 1) {f : Field}
    (hf : SmoothPeriodic f) : convolve α f = Synthesis.potential α f := by
  funext x
  let F := fun (k : Mode) (z : Point) =>
    (fourier f k * Synthesis.basis k x) * ((potential α z : ℂ) * Shift.phase k z)
  have hi (k : Mode) : IntegrableOn (F k) cell :=
    (phase_integrable (potential_integrable hα h1) k).const_mul _
  have hnorm (k : Mode) (z : Point) : ‖F k z‖ = ‖fourier f k‖ * ‖potential α z‖ := by
    simp [F, Synthesis.basis_norm, phase_norm]
  have hsum : Summable fun k => ∫ z in cell, ‖F k z‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact (Synthesis.moments hf).summable.mul_right _
  have hseries (z : Point) : ((potential α z * f (x-z) : ℝ) : ℂ) = ∑' k, F k z := by
    have hf' : (f (x-z) : ℂ) = Synthesis.series (fourier f) (x-z) := by
      rw [← Synthesis.realSeries_eq (Synthesis.fourier_symmetric f), Synthesis.inversion hf]
    rw [Complex.ofReal_mul, hf', Synthesis.series, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [basis_sub]
    unfold F
    ring
  apply Complex.ofReal_injective
  have hs : Synthesis.Symmetric (fun k => (symbol α k : ℂ) * fourier f k) := by
    intro k
    simp only [map_mul, Complex.conj_ofReal, Synthesis.fourier_symmetric f k, Constant.symbol_neg]
  rw [convolve, ← integral_complex_ofReal, Synthesis.potential, Synthesis.realSeries_eq hs]
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm hi hsum, Synthesis.series]
  refine tsum_congr fun k ↦ ?_
  rw [show F k = fun z =>
    (fourier f k * Synthesis.basis k x) * ((potential α z : ℂ) * Shift.phase k z) from rfl,
    integral_const_mul, potential_transform hα h1]
  ring

theorem velocity_as_convolution_gradient (hα : 0 < α) (h1 : α < 1) {f : Field}
    (hf : SmoothPeriodic f) :
    Synthesis.velocity α f = Synthesis.rotatedGradient (convolve α f) := by
  rw [potential_convolution hα h1 hf]
  exact Synthesis.velocity_as_potential (by linarith) hf


theorem torusHeat_even (t : ℝ) (z : Point) : torusHeat t (-z) = torusHeat t z := by
  unfold torusHeat
  rw [← (Equiv.neg Mode).tsum_eq (fun j ↦ heat t (-z + lattice j))]
  refine tsum_congr fun j ↦ ?_
  have h : -z + lattice (-j) = -(z + lattice j) := by
    ext <;> simp [lattice,add_comm]
  rw [Equiv.neg_apply, h]
  simp only [heat, Kernel.radius, Prod.fst_neg, Prod.snd_neg, neg_sq]

theorem long_even (α : ℝ) (z : Point) : long α (-z) = long α z := by
  unfold long Synthesis.realSeries Synthesis.series
  apply congrArg Complex.re
  refine Eq.trans ((Equiv.neg Mode).tsum_eq (fun k ↦ longCoeff α k * Synthesis.basis k (-z))).symm ?_
  refine tsum_congr fun k ↦ ?_
  have he : energy (-k) = energy k := by simp [energy]
  have hb : Synthesis.basis (-k) (-z) = Synthesis.basis k z := by
    simp [Synthesis.basis, Synthesis.character, Constant.angle_apply]
  rw [Equiv.neg_apply, hb]
  simp [longCoeff, response, he]

theorem potential_even (α : ℝ) (z : Point) : potential α (-z) = potential α z := by
  simp only [potential, short, integrand, centered, torusHeat_even, long_even]

end Gsqg.HeatPotential
