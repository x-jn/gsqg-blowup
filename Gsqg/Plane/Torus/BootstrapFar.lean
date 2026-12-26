module

public import Gsqg.Plane.Exterior.CoreVelocity

/-!
# Off-support increments for all periodic copies

The entire lifted support can be unbounded. Each observation point must
stay away from each copy, with no restriction on the joining segment.
The proof uses the integrable two-tail majorant of the planar core bound.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace Gsqg.Plane.Torus
open Local Exterior

variable {α R : ℝ}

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

theorem core_separated (ha : 0 < α) (hu : α < 1) (hr : 0 < R)
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 2)
    (x y : Point)
    (hs : ∀ z, f z ≠ 0 → R / 2 ≤ ‖x - L.symm z‖ ∧ R / 2 ≤ ‖y - L.symm z‖) :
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
    have hsep (p : Point) (h : R / 2 ≤ ‖p - L.symm z‖) : r < ‖L p - z‖ := by
      have he := norm_L_symm (L p - z)
      rw [map_sub, L.symm_apply_apply] at he
      unfold r
      linarith only [he,h,hr]
    have hq := tail_increment ha hu hp (hsep x (hs z hz).1) (hsep y (hs z hz).2)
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

end Gsqg.Plane.Torus
