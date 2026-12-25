module

public import Gsqg.Spread
public import Gsqg.Kernel
public import Gsqg.Cusp

@[expose] public section

/-!
# Endpoint costs in the strip estimates

The growth factors and the horizontal mass in the final remark of §6.
The assertions concern the estimates used in the proof. They do not assert
any behaviour of the optimal choice of the first scale or of a lifespan.
-/

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology ENNReal

namespace Gsqg.EndpointCosts

/-- At the Euler exponent, changing the width does not amplify the amplitude. -/
theorem amplitude (a R w : ℝ) : a * (R / w) ^ (0 : ℝ) = a := by
  rw [Real.rpow_zero, mul_one]

private theorem lower_limit :
    Tendsto (fun α : ℝ => 1 - α) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

theorem scale_limit :
    Tendsto (fun α : ℝ => log (4 / α) / α) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun α : ℝ => 4 / α) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 4 by norm_num)
  simpa only [Function.comp_def, div_eq_mul_inv] using
    (Real.tendsto_log_atTop.comp h).atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero

/-- The explicit minimum in §6, item 9 has leading constant one. -/
theorem count_ratio :
    Tendsto (fun α : ℝ => (Spread.count α : ℝ) / (log (4 / α) / α))
      (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun α : ℝ => 1 + (log (4 / α) / α)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp scale_limit)
  have hp : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < log (4 / α) / α :=
    scale_limit.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower_limit hu ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hp] with α ha hpos
    rw [le_div_iff₀ hpos, ← mul_div_assoc]
    exact (Spread.count_bounds ha.1 ha.2).1
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hp] with α ha hpos
    rw [div_le_iff₀ hpos, add_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    exact (Spread.count_bounds ha.1 ha.2).2.le

theorem count_real_limit :
    Tendsto (fun α => (Spread.count α : ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (lower_limit.pos_mul_atTop zero_lt_one scale_limit)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ha
  simpa only [← mul_div_assoc] using (Spread.count_bounds ha.1 ha.2).1

theorem count_limit : Tendsto Spread.count (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [count_real_limit.eventually_ge_atTop (n : ℝ)] with α ha
  exact_mod_cast ha

theorem exponent_limit :
    Tendsto (fun α : ℝ => 10 / α + 8 * (Spread.count α : ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 10 by norm_num))
  filter_upwards with α
  rw [div_eq_mul_inv]
  exact le_add_of_nonneg_right (by positivity)

/-- The tail already prevents horizontal integrability at every height. -/
theorem horizontal_not_integrable (Y : ℝ) :
    ¬ Integrable (fun X : ℝ => (X ^ 2 + Y ^ 2) ^ (-(1 / 2) : ℝ)) := by
  intro h
  let r := max 1 |Y|
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have hi : IntegrableOn (fun X : ℝ => X ^ (-1 : ℝ)) (Ioi r) := by
    refine (h.const_mul 2).integrableOn.mono' ?_ ?_
    · simp only [Real.rpow_neg_one]
      exact measurable_id.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    have hx := hr.trans (mem_Ioi.mp hX)
    have hy := (le_max_right 1 |Y|).trans (mem_Ioi.mp hX).le
    have hp : 0 < X ^ 2 + Y ^ 2 := by positivity
    have hs : √(X ^ 2 + Y ^ 2) ≤ 2 * X := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_le_sq.mpr (hy.trans (le_abs_self X))]
    rw [Real.norm_eq_abs, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr hx),
      Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ hx (Real.sqrt_pos.mpr hp), one_mul]
    exact hs
  exact (lt_irrefl (-1 : ℝ)) ((integrableOn_Ioi_rpow_iff hr).mp hi)

/-- Use the extended nonnegative integral so the divergence is explicit. -/
theorem horizontal (Y : ℝ) :
    (∫⁻ X : ℝ, ENNReal.ofReal ((X ^ 2 + Y ^ 2) ^ (-(1 / 2) : ℝ))) = ∞ := by
  by_contra h
  apply horizontal_not_integrable Y
  have hm : Measurable (fun X : ℝ => (X ^ 2 + Y ^ 2) ^ (-(1 / 2) : ℝ)) := by fun_prop
  exact ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun X => by
    exact Real.rpow_nonneg (add_nonneg (sq_nonneg X) (sq_nonneg Y)) _)).mpr
    (lt_top_iff_ne_top.mpr h)⟩

theorem horizontal_kernel (Y : ℝ) :
    (∫⁻ X : ℝ, ENNReal.ofReal (Kernel.singular 0 (X, Y))) = ∞ := by
  rw [← horizontal Y]
  refine lintegral_congr fun X => ?_
  simp only [Kernel.singular, Kernel.radius, sub_zero, Real.rpow_neg_one,
    Real.sqrt_eq_rpow, Real.rpow_neg (add_nonneg (sq_nonneg X) (sq_nonneg Y))]

/-- In particular, no finite slab bound in Lemma 6.2(e) persists at zero. -/
theorem strip_mass_zero {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (∫⁻ z : Kernel.Plane in {z | |z.2 - y| ≤ r}, ENNReal.ofReal (Kernel.singular 0 z)) = ∞ := by
  have hs : {z : Kernel.Plane | |z.2 - y| ≤ r} = univ ×ˢ Icc (y - r) (y + r) := by
    ext z
    simp only [mem_ofPred_eq, abs_le, mem_prod, mem_univ, true_and, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hs, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm' _ (Kernel.singular_measurable 0).ennreal_ofReal]
  simp only [horizontal_kernel, setLIntegral_const, Real.volume_Icc]
  exact ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- The explicit upper-bound coefficient in Lemma 6.2(e) grows at both endpoints. -/
theorem strip_cost_zero :
    Tendsto (fun α : ℝ => 8 / (1 - α) + 4 * (1 + 1 / α)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 4 by norm_num))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ha
  rw [one_div]
  linarith [show 0 < (8 : ℝ) / (1 - α) from div_pos (by norm_num) (sub_pos.mpr ha.2)]

theorem strip_cost_one :
    Tendsto (fun α : ℝ => 8 / (1 - α) + 4 * (1 + 1 / α)) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h' : Tendsto (fun α : ℝ => α) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h'
    · filter_upwards [self_mem_nhdsWithin] with α ha
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp ha))
  refine tendsto_atTop_mono' _ ?_
    (h.inv_tendsto_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 8 by norm_num))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α ha
  rw [div_eq_mul_inv]
  have hp := ha.1
  exact le_add_of_nonneg_right (by positivity)

/-- The positive kernel majorant used in §§3–6 fails to be locally integrable
at the other endpoint, even after restricting to a small cone. -/
theorem singular_one : ¬ LocallyIntegrable (Kernel.singular 1) volume := by
  intro h
  have h' := h.integrableOn_isCompact (isCompact_closedBall (0 : Kernel.Plane) 1)
  rw [← integrable_indicator_iff measurableSet_closedBall, Measure.volume_eq_prod] at h'
  refine Cusp.not_integrable_cone _ (a := 0) (ε := 1) (C := 1 / 2)
    zero_lt_one (by norm_num) ?_ h'
  intro x hx y hy
  have hx0 := hx.1
  have hy' : |y| ≤ x := abs_le.mpr (by constructor <;> linarith [hy.1, hy.2])
  have hm : (x, y) ∈ Metric.closedBall (0 : Kernel.Plane) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hx0]
    exact (max_le le_rfl hy').trans hx.2.le
  rw [indicator_of_mem hm, abs_of_nonneg (Kernel.singular_nonneg _ _)]
  have hp : 0 < x ^ 2 + y ^ 2 := by positivity
  simp only [Kernel.singular, Kernel.radius, show (-1 - 1 : ℝ) = -(2 : ℝ) by norm_num,
    Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hp.le]
  rw [← one_div (x ^ 2 + y ^ 2), div_le_div_iff₀ (by positivity) hp]
  nlinarith [sq_le_sq.mpr (hy'.trans (le_abs_self x))]

end Gsqg.EndpointCosts
