module

public import Gsqg.Plane.Exterior.Coordinates

/-!
# The contribution of the transported core

The slope estimate is needed only for pairs of exterior points.
The segment joining them may cross the support of the core.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

variable {α R : ℝ}

theorem sublinear_growth (ha : 0 < α) (hu : α < 1)
    (hr : 0 < R) {r : ℝ} (ht : 0 ≤ r) :
    r ^ (1 - α) ≤ R ^ (-α) * (R + r) := by
  rcases le_or_gt r R with h | h
  · refine (Real.rpow_le_rpow ht h (sub_nonneg.mpr hu.le)).trans ?_
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one hr.ne']
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) (by positivity)
  · rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one (hr.trans h).ne']
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr h.le (neg_nonpos.mpr ha.le))
      (le_add_of_nonneg_left hr.le) ht (by positivity)

theorem core_growth (ha : 0 < α) (hu : α < 1) (hr : 0 < R)
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 2) (x : Point) :
    ‖inc α f x‖ ≤ 4 * incrementConstant α * R ^ (-α) * (R + ‖x‖) := by
  refine (norm_L_symm _).trans ((norm_centeredVelocity_le ha hu hf hb (L x)).trans ?_)
  have hh := sublinear_growth ha hu hr (norm_nonneg (L x))
  have he := mul_le_mul_of_nonneg_left
    (show R + ‖L x‖ ≤ 2 * (R + ‖x‖) by linarith [norm_L_upper x])
    (show 0 ≤ R ^ (-α) by positivity)
  exact (mul_le_mul_of_nonneg_left (hh.trans he)
    (mul_nonneg (incrementConstant_nonneg ha hu) zero_le_two)).trans_eq (by ring)

private theorem tail_increment (ha : 0 < α) (hu : α < 1)
    {x y : E} (hr : 0 < R) (hx : R < ‖x‖) (hy : R < ‖y‖) :
    ‖kernel α x - kernel α y‖ ≤ 4 * α * rieszConstant α *
      (kernelTail α R x + kernelTail α R y) * ‖x-y‖ := by
  have hc := rieszConstant_pos ha hu
  have hex : kernelTail α R x = ‖x‖ ^ (-(2 + α)) := by
    rw [kernelTail, indicator_of_mem (mem_Ioi.mpr hx)]
  have hey : kernelTail α R y = ‖y‖ ^ (-(2 + α)) := by
    rw [kernelTail, indicator_of_mem (mem_Ioi.mpr hy)]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · refine (norm_kernel_sub_le ha hu (hr.trans hx) le_rfl h).trans ?_
    rw [← hex]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (kernelTail_nonneg α R y)) (by positivity)) (norm_nonneg _)
  · refine (norm_kernel_sub_le ha hu (hr.trans hy) h le_rfl).trans ?_
    rw [← hey]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (kernelTail_nonneg α R x)) (by positivity)) (norm_nonneg _)

def farCoefficient (α : ℝ) : ℝ :=
  32 * α * rieszConstant α * tailConstant α * (1/4 : ℝ) ^ (-α)

theorem farCoefficient_nonneg (ha : 0 < α) (hu : α < 1) :
    0 ≤ farCoefficient α := by
  unfold farCoefficient
  have hc := rieszConstant_pos ha hu
  have ht := tailConstant_nonneg ha
  positivity

theorem core_far (ha : 0 < α) (hu : α < 1) (hr : 0 < R)
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 2)
    (hs : ∀ z, f z ≠ 0 → ‖L.symm z‖ ≤ R / 2)
    (x y : Point) (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) :
    ‖inc α f x - inc α f y‖ ≤ farCoefficient α * R ^ (-α) * ‖x-y‖ := by
  change ‖L.symm _ - L.symm _‖ ≤ _
  rw [← map_sub]
  refine (norm_L_symm _).trans ?_
  rw [Function.comp_apply, Function.comp_apply, centeredVelocity_sub ha hu hf hb]
  let r := (1/4 : ℝ) * R
  have hp : 0 < r := by unfold r; positivity
  have hi := kernelTail_integrable ha hp
  have hc := rieszConstant_pos ha hu
  let D := 16 * α * rieszConstant α * ‖x-y‖
  have hD : 0 ≤ D := by unfold D; positivity
  have hm : Integrable (fun z : E =>
      D * (kernelTail α r (L x-z) + kernelTail α r (L y-z))) :=
    ((hi.comp_sub_left (L x)).add (hi.comp_sub_left (L y))).const_mul D
  refine (norm_integral_le_of_norm_le hm (Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : f z = 0
    · rw [hz, zero_smul, norm_zero]
      exact mul_nonneg hD (add_nonneg (kernelTail_nonneg _ _ _) (kernelTail_nonneg _ _ _))
    have hsep (p : Point) (h : R ≤ ‖p‖) : r < ‖L p - z‖ := by
      have he := norm_L_symm (L p - z)
      rw [map_sub, L.symm_apply_apply] at he
      unfold r
      linarith only [he,h,hs z hz,hr,norm_sub_norm_le p (L.symm z)]
    have hq := tail_increment ha hu hp (hsep x hx) (hsep y hy)
    rw [sub_sub_sub_cancel_right, ← map_sub] at hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_left (norm_L_upper _)
      (mul_nonneg (by positivity) (add_nonneg (kernelTail_nonneg _ _ _)
        (kernelTail_nonneg _ _ _))))
    rw [norm_smul, kernelIncrement]
    refine (mul_le_mul (hb z) hq' (norm_nonneg _) zero_le_two).trans_eq ?_
    unfold D
    ring
  · rw [integral_const_mul, integral_add (hi.comp_sub_left (L x)) (hi.comp_sub_left (L y)),
      integral_sub_left_eq_self (kernelTail α r) volume (L x),
      integral_sub_left_eq_self (kernelTail α r) volume (L y), kernelTail_mass ha hp,
      farCoefficient, show r = (1/4 : ℝ) * R by rfl,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) hr.le]
    unfold D
    exact le_of_eq (by ring)

end Gsqg.Plane.Exterior
