module

public import Gsqg.Plane.Increments

/-!
# The integrable weight for one spatial derivative

This estimate applies to any integrand whose density is bounded by both
`m` and `l * ‖z‖` at the singularity of the differentiated kernel.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane

variable {α m l : ℝ}

def derivativeWeight (α m l : ℝ) (z : E) : ℝ :=
  min m (l * ‖z‖) * ‖z‖ ^ (-(2 + α))

def derivativeWeightConstant (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - α) * (∫ z, kernelNear α 1 z) / (α * rieszConstant α) + tailConstant α

theorem derivativeWeightConstant_nonneg (ha : 0 < α) (hu : α < 1) :
    0 ≤ derivativeWeightConstant α :=
  add_nonneg (div_nonneg (mul_nonneg (by positivity) (kernelNear_mass_nonneg _ _))
    (mul_pos ha (rieszConstant_pos ha hu)).le) (tailConstant_nonneg ha)

theorem derivativeWeight_nonneg (α : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l) (z : E) :
    0 ≤ derivativeWeight α m l z := by
  unfold derivativeWeight
  positivity

theorem measurable_derivativeWeight (α m l : ℝ) : Measurable (derivativeWeight α m l) :=
  (measurable_const.min (measurable_const.mul measurable_id.norm)).mul
    (measurable_id.norm.pow_const _)

private theorem derivativeWeight_majorant (ha : 0 < α) (hu : α < 1)
    (hm : 0 ≤ m) (hl : 0 ≤ l) {r : ℝ} (hr : 0 < r) (z : E) :
    derivativeWeight α m l z ≤
      l / (α * rieszConstant α) * kernelNear α (2 * r) z + m * kernelTail α r z := by
  have hc := mul_pos ha (rieszConstant_pos ha hu)
  rw [derivativeWeight]
  rcases le_or_gt ‖z‖ r with hz | hz
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hm (kernelTail_nonneg _ _ _))
    rw [kernelNear, indicator_of_mem (mem_ball_zero_iff.mpr (hz.trans_lt (by linarith))),
      norm_kernel ha hu, ← mul_assoc, div_mul_cancel₀ l hc.ne']
    rcases eq_or_ne z 0 with rfl | hn
    · rw [norm_zero, mul_zero, zero_mul]; positivity
    rw [show -(1 + α) = -(2 + α) + 1 by ring,
      Real.rpow_add_one (norm_ne_zero_iff.mpr hn)]
    exact le_of_eq (by ring)
  · refine le_add_of_nonneg_of_le (mul_nonneg (div_nonneg hl hc.le)
      (kernelNear_nonneg _ _ _)) ?_
    rw [kernelTail, indicator_of_mem (mem_Ioi.mpr hz)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

theorem derivativeWeight_integrable (ha : 0 < α) (hu : α < 1)
    (hm : 0 ≤ m) (hl : 0 ≤ l) : Integrable (derivativeWeight α m l) := by
  have hi := (kernelNear_integrable ha hu (2 * 1)).const_mul (l / (α * rieszConstant α))
  have hj := (kernelTail_integrable ha zero_lt_one).const_mul m
  refine (hi.add hj).mono' (measurable_derivativeWeight _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (derivativeWeight_nonneg _ hm hl z)]
  exact derivativeWeight_majorant ha hu hm hl zero_lt_one z

theorem integral_derivativeWeight_le_split (ha : 0 < α) (hu : α < 1)
    (hm : 0 ≤ m) (hl : 0 ≤ l) {r : ℝ} (hr : 0 < r) :
    (∫ z, derivativeWeight α m l z) ≤
      l / (α * rieszConstant α) * ((2 * r) ^ (1 - α) * (∫ z, kernelNear α 1 z)) +
      m * (tailConstant α * r ^ (-α)) := by
  have hi := (kernelNear_integrable ha hu (2 * r)).const_mul (l / (α * rieszConstant α))
  have hj := (kernelTail_integrable ha hr).const_mul m
  refine (integral_mono (derivativeWeight_integrable ha hu hm hl) (hi.add hj)
    (derivativeWeight_majorant ha hu hm hl hr)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_const_mul, integral_const_mul,
    kernelNear_mass_scale ha hu (mul_pos zero_lt_two hr), kernelTail_mass ha hr]

/-- The two terms are balanced at radius `m / l`. Both degenerate cases
are included, in particular zero Lipschitz seminorm. -/
theorem integral_derivativeWeight_le (ha : 0 < α) (hu : α < 1)
    (hm : 0 ≤ m) (hl : 0 ≤ l) :
    (∫ z, derivativeWeight α m l z) ≤ derivativeWeightConstant α * m ^ (1 - α) * l ^ α := by
  rcases hm.eq_or_lt with rfl | hm
  · have hz : derivativeWeight α 0 l = 0 := funext fun z => by
      rw [derivativeWeight, min_eq_left (by positivity), zero_mul, Pi.zero_apply]
    simp [hz, Real.zero_rpow (sub_pos.mpr hu).ne']
  rcases hl.eq_or_lt with rfl | hl
  · have hz : derivativeWeight α m 0 = 0 := funext fun z => by
      rw [derivativeWeight, zero_mul, min_eq_right hm.le, zero_mul, Pi.zero_apply]
    simp [hz, Real.zero_rpow ha.ne']
  have hr := div_pos hm hl
  have he : l * (m / l) ^ (1 - α) = m ^ (1 - α) * l ^ α := by
    rw [Real.div_rpow hm.le hl.le, ← mul_div_assoc, div_eq_iff (Real.rpow_pos_of_pos hl _).ne',
      mul_assoc (m ^ (1 - α)), ← Real.rpow_add hl, show α + (1 - α) = 1 by ring,
      Real.rpow_one, mul_comm]
  have he' : m * (m / l) ^ (-α) = m ^ (1 - α) * l ^ α := by
    rw [← he, show 1 - α = -α + 1 by ring, Real.rpow_add_one hr.ne']
    field_simp
  refine (integral_derivativeWeight_le_split ha hu hm.le hl.le hr).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, derivativeWeightConstant,
    mul_assoc (_ + _), add_mul]
  conv_rhs =>
    lhs; rw [← he]
  conv_rhs =>
    rhs; rw [← he']
  ring


end Gsqg.Plane
