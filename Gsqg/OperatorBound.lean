module

public import Gsqg.HeatBound

@[expose] public section

/-!
# The uniform operator bound in ou:local

Split the Gamma integral at time one. Fubini at short times uses a summable
Fourier majorant depending on f, but the resulting bound uses only its sup
norm. At long times the coefficient moment is finite by exponential decay.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Real
namespace Gsqg.HeatBound

open HeatKernel Synthesis

variable {α M : ℝ} {f : Field} {v : Point}

def shortSymbol (α : ℝ) (k : Mode) :=
  ∫ t in Ioc (0:ℝ) 1, t ^ (-α/2) * response k t

def longSymbol (α : ℝ) (k : Mode) :=
  ∫ t in Ioi (1:ℝ), t ^ (-α/2) * response k t

theorem split_symbol (h1 : α < 1) (k : Mode) :
    symbol α k = (Gamma (1-α/2))⁻¹ * (shortSymbol α k + longSymbol α k) := by
  obtain ⟨hi,h⟩ := symbol_eq h1 k
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))] at h
  exact h.symm

theorem long_summable (hα : 0 < α) (h1 : α < 1) :
    Summable (fun k => |longSymbol α k| * weight k) := by
  have h := (HeatPotential.long_moments hα h1 1).mul_left ((2*π)^2)
  refine h.congr fun k => ?_
  simp only [HeatPotential.longCoeff, pow_one, norm_smul, Real.norm_of_nonneg
    (show 0 ≤ ((2*π)^2)⁻¹ by positivity), Complex.norm_real, Real.norm_eq_abs, longSymbol]
  field_simp

def longConstant (α : ℝ) := ∑' k, |longSymbol α k| * weight k

theorem longConstant_nonneg (α : ℝ) : 0 ≤ longConstant α :=
  tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (weight_pos k).le

/-- The large-time constant is independent of all norms of f. -/
theorem long_estimate (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hM : ∀ y, |f y| ≤ M) (x : Point) :
    Summable (fun k => (longSymbol α k : ℂ) * modeD f v x k) ∧
    ‖∑' k, (longSymbol α k : ℂ) * modeD f v x k‖ ≤ longConstant α * M := by
  have h (k : Mode) :
      ‖(longSymbol α k : ℂ) * modeD f v x k‖ ≤ |longSymbol α k| * weight k * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((modeD_bound hv f x k).trans
      (mul_le_mul_of_nonneg_left (fourier_bound hM k) (weight_pos k).le)) (abs_nonneg _)
  exact ⟨Summable.of_norm_bounded ((long_summable hα h1).mul_right M) h,
    tsum_of_norm_bounded ((long_summable hα h1).hasSum.mul_right M) h⟩

theorem power_integrable {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ => t ^ r) (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  exact hr

theorem response_bound (k : Mode) {t : ℝ} (ht : 0 ≤ t) : |response k t| ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk, response]
  rw [response, ite_eq_right hk, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (energy_pos hk).le ht)

/-- Exchange the Fourier sum and the Gamma integral over the initial time segment. -/
theorem short_integral (h1 : α < 1) (hv : UnitDirection v)
    (hf : SmoothPeriodic f) (x : Point) :
    Summable (fun k => (shortSymbol α k : ℂ) * modeD f v x k) ∧
    (∑' k, (shortSymbol α k : ℂ) * modeD f v x k) =
      ∫ t in Ioc (0:ℝ) 1, (↑(t ^ (-α/2)) : ℂ) * smoothed f v x t := by
  let F := fun (k : Mode) (t : ℝ) =>
    ((t ^ (-α/2) * response k t : ℝ) : ℂ) * modeD f v x k
  have hi (k : Mode) : IntegrableOn (F k) (Ioc (0:ℝ) 1) :=
    ((symbol_eq h1 k).1.mono_set Ioc_subset_Ioi_self).integrable.ofReal.mul_const _
  have hp := power_integrable (show -1 < -α/2 by linarith)
  have hs : Summable fun k => ∫ t in Ioc (0:ℝ) 1, ‖F k t‖ := by
    refine ((modeD_summable hv hf x).mul_left (∫ t in Ioc (0:ℝ) 1, t ^ (-α/2))).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => ?_)
    rw [← integral_mul_const]
    apply integral_mono_ae (hi k).integrable.norm (hp.integrable.mul_const _)
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht.1 (-α/2))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (Real.rpow_pos_of_pos ht.1 _).le (response_bound k ht.1.le)) (norm_nonneg _)
  have he (k : Mode) : (shortSymbol α k : ℂ) * modeD f v x k = ∫ t in Ioc (0:ℝ) 1, F k t := by
    unfold F shortSymbol
    rw [integral_mul_const, integral_complex_ofReal]
  simp_rw [he]
  refine ⟨Summable.of_norm_bounded hs (fun _ => norm_integral_le_integral_norm _), ?_⟩
  rw [integral_tsum_of_summable_integral_norm hi hs]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  simp only [F, Complex.ofReal_mul, mul_assoc, smoothed, tsum_mul_left]

def shortConstant (α : ℝ) := (∫ t in Ioc (0:ℝ) 1, t ^ (-α/2 - 1/2)) * 2

theorem shortConstant_nonneg (α : ℝ) : 0 ≤ shortConstant α :=
  mul_nonneg (setIntegral_nonneg measurableSet_Ioc (fun _ ht =>
    Real.rpow_nonneg ht.1.le _)) (by norm_num)

/-- The integrable power t^(-(1+α)/2) is where α < 1 is used. -/
theorem short_estimate (h1 : α < 1) (hv : UnitDirection v)
    (hf : SmoothPeriodic f) (hM : ∀ y, |f y| ≤ M) (x : Point) :
    ‖∑' k, (shortSymbol α k : ℂ) * modeD f v x k‖ ≤ shortConstant α * M := by
  rw [(short_integral h1 hv hf x).2, shortConstant, ← integral_mul_const, ← integral_mul_const]
  have hi := power_integrable (show -1 < -α/2 - 1/2 by linarith)
  apply norm_integral_le_of_norm_le ((hi.integrable.mul_const 2).mul_const M)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le]
  refine (mul_le_mul_of_nonneg_left (smoothed_small ht.1 hv hf hM x)
    (Real.rpow_pos_of_pos ht.1 _).le).trans_eq ?_
  rw [Real.rpow_sub ht.1, Real.sqrt_eq_rpow]
  ring

/-- This constant may diverge as α approaches an endpoint. -/
def operatorConstant (α : ℝ) :=
  (Gamma (1-α/2))⁻¹ * (shortConstant α + longConstant α)

theorem operatorConstant_nonneg (h1 : α < 1) : 0 ≤ operatorConstant α :=
  mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos (by linarith : 0 < 1-α/2)).le)
    (add_nonneg (shortConstant_nonneg _) (longConstant_nonneg _))

theorem component_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hf : SmoothPeriodic f) (hM : ∀ y, |f y| ≤ M) (x : Point)
    {d : Mode → ℝ} (hd : ∀ k, d k = Constant.angle k v) :
    |realSeries (coeff α f d) x| ≤ operatorConstant α * M := by
  obtain ⟨hl, hle⟩ := long_estimate hα h1 hv hM x
  have hs := (short_integral h1 hv hf x).1
  let r := (Gamma (1-α/2))⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (Gamma_pos_of_pos (by linarith : 0 < 1-α/2)).le
  have he (k : Mode) : coeff α f d k * basis k x =
      (r : ℂ) * ((shortSymbol α k : ℂ) * modeD f v x k +
        (longSymbol α k : ℂ) * modeD f v x k) := by
    rw [coeff, hd k, split_symbol h1 k, modeD, Complex.ofReal_mul, Complex.ofReal_add]
    unfold r
    ring
  refine (Complex.abs_re_le_norm (series (coeff α f d) x)).trans ?_
  unfold series
  simp_rw [he]
  rw [tsum_mul_left, hs.tsum_add hl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    operatorConstant, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (short_estimate h1 hv hf hM x) hle)

/-- Both components of the actual rotated gradient satisfy the same bound. -/
theorem velocity_bound (hα : 0 < α) (h1 : α < 1)
    (hf : SmoothPeriodic f) (hM : ∀ y, |f y| ≤ M) (x : Point) :
    ‖velocity α f x‖ ≤ operatorConstant α * M := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨component_bound hα h1 (v := (0,-1)) (by simp [UnitDirection]) hf hM x
      (d := west) (fun k => by simp [Constant.angle_apply, west]),
    component_bound hα h1 (v := (1,0)) (by simp [UnitDirection]) hf hM x
      (d := north) (fun k => by simp [Constant.angle_apply, north])⟩

/-- The gradient estimate applied after (ou:moser), with the operator norm
induced by the product norm on the lift. -/
theorem derivative_bound (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f)
    (hM : ∀ y, ‖fderiv ℝ f y‖ ≤ M) (x : Point) :
    ‖fderiv ℝ (velocity α f) x‖ ≤ operatorConstant α * M :=
  Shear.velocity_derivative_bound hf (by linarith) (operatorConstant_nonneg h1)
    ((norm_nonneg _).trans (hM 0))
    (fun _ hg _ _ hb => velocity_bound hα h1 hg hb) hM x

theorem difference (hα : 0 < α) (h1 : α < 1) :
    Uniqueness.OperatorBound α (operatorConstant α) := by
  intro f g u w hf hg hu hw hpu hpw hlu hlw B hB x _
  let z := fun y => f y - g y
  have hz : SmoothPeriodic z :=
    ⟨hf.1.sub hg.1, fun y k => by simp only [z, hf.2 y k, hg.2 y k]⟩
  have he : (fun y => u y - w y) = velocity α z :=
    FourierUnique.velocity_unique (hu.sub hw)
      (velocity_smooth (by linarith : α ≤ 2) hz).continuous
      (fun y k => by simp only [hpu y k, hpw y k]) (velocity_periodic _ _)
      (Parseval.velocityLaw_sub hf.1.continuous hg.1.continuous hu hw hlu hlw)
      (velocity_law (by linarith) hz)
  change ‖(fun y => u y - w y) x‖ ≤ _
  rw [he]
  exact velocity_bound hα h1 hz (Uniqueness.lift_bound hf.2 hg.2 hB) x

/-- The L∞ operator estimate used by the maximum principle, with no kernel
identification or local theory assumptions. -/
theorem operator_bound (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ Uniqueness.OperatorBound α C :=
  ⟨operatorConstant α, operatorConstant_nonneg h1, difference hα h1⟩

end Gsqg.HeatBound
