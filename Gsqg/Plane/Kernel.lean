module

public import Gsqg.Plane.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The planar gSQG velocity

The near kernel is locally integrable when `α < 1`. For the far field we
use a bound on the kernel and the mass of the scalar. In particular the
definition by convolution has an absolutely convergent integral at every
point, even when the mean of the datum is nonzero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace

namespace Gsqg.Plane

theorem norm_rot (x : E) : ‖rot x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, rot, add_comm]

/-- The quarter turn of the velocity law as a real linear isometry. -/
def rotLI : E →ₗᵢ[ℝ] E where
  toFun := rot
  map_add' x y := by ext i; fin_cases i <;> simp [rot, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [rot]
  norm_map' := norm_rot

theorem continuous_rot : Continuous rot := rotLI.continuous

theorem rot_smul (c : ℝ) (x : E) : rot (c • x) = c • rot x := rotLI.map_smul c x

theorem rot_neg (x : E) : rot (-x) = -rot x := rotLI.map_neg x

theorem kernel_zero (α : ℝ) : kernel α 0 = 0 := by
  rw [kernel, show rot 0 = 0 from rotLI.map_zero, smul_zero]

theorem kernel_neg (α : ℝ) (x : E) : kernel α (-x) = -kernel α x := by
  rw [kernel, norm_neg, rot_neg, smul_neg]
  rfl

theorem measurable_kernel (α : ℝ) : Measurable (kernel α) :=
  (measurable_const.mul (measurable_id.norm.pow_const _)).smul continuous_rot.measurable

theorem kernel_smooth_off_zero (α : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (kernel α) x := by
  have hr : ContDiffAt ℝ ∞ rot x := rotLI.toContinuousLinearMap.contDiff.contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x :=
    ContDiffAt.norm ℝ (contDiffAt_id : ContDiffAt ℝ ∞ (id : E → E) x) hx
  exact (contDiffAt_const.mul (hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hx))).smul hr

variable {α : ℝ}

theorem rieszConstant_pos (ha : 0 < α) (hu : α < 1) : 0 < rieszConstant α :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by linarith)))

theorem norm_kernel (ha : 0 < α) (hu : α < 1) (x : E) :
    ‖kernel α x‖ = α * rieszConstant α * ‖x‖ ^ (-(1 + α)) := by
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, kernel_zero, norm_zero, Real.zero_rpow (by linarith), mul_zero]
  have hc := rieszConstant_pos ha hu
  rw [kernel, norm_smul, norm_rot, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
    mul_assoc, ← Real.rpow_add_one (norm_ne_zero_iff.mpr hx), show -2 - α + 1 = -(1 + α) by ring]

theorem kernel_locallyIntegrable (ha : 0 < α) (hu : α < 1) :
    LocallyIntegrable (kernel α) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := α * rieszConstant α) (α := 1 + α)
    (by simp [E]) (by simp [E]; linarith) ?_ (measurable_kernel α).aestronglyMeasurable
  exact Eventually.of_forall fun x => (norm_kernel ha hu x).le

theorem kernel_integrableOn_ball (ha : 0 < α) (hu : α < 1) (R : ℝ) :
    IntegrableOn (kernel α) (ball (0 : E) R) :=
  ((kernel_locallyIntegrable ha hu).integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

theorem norm_kernel_le_of_le (ha : 0 < α) (hu : α < 1) {r : ℝ} (hr : 0 < r)
    {x : E} (hx : r ≤ ‖x‖) :
    ‖kernel α x‖ ≤ α * rieszConstant α * r ^ (-(1 + α)) := by
  rw [norm_kernel ha hu]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hx (by linarith))
    (mul_pos ha (rieszConstant_pos ha hu)).le

theorem norm_kernel_le_outside_unit (ha : 0 < α) (hu : α < 1) {x : E} (hx : 1 ≤ ‖x‖) :
    ‖kernel α x‖ ≤ α * rieszConstant α := by
  simpa using norm_kernel_le_of_le ha hu zero_lt_one hx

def kernelNear (α r : ℝ) : E → ℝ :=
  (ball (0 : E) r).indicator (fun z => ‖kernel α z‖)

theorem kernelNear_integrable (ha : 0 < α) (hu : α < 1) (r : ℝ) :
    Integrable (kernelNear α r) := by
  rw [kernelNear, integrable_indicator_iff measurableSet_ball]
  exact Integrable.norm (kernel_integrableOn_ball ha hu r)

/-- This majorant combines a near integral and a far mass estimate.
Both terms are integrable separately at each fixed spatial point. -/
theorem velocity_majorant (ha : 0 < α) (hu : α < 1) {r : ℝ} (hr : 0 < r)
    (f : Data) {M : ℝ} (hM : ∀ y : E, ‖f y‖ ≤ M) (x y : E) :
    ‖f y • kernel α (x - y)‖ ≤ M * kernelNear α r (x - y) +
      (α * rieszConstant α * r ^ (-(1 + α))) * ‖f y‖ := by
  rw [norm_smul, kernelNear]
  by_cases h : x - y ∈ ball (0 : E) r
  · rw [indicator_of_mem h]
    have hc := rieszConstant_pos ha hu
    exact (mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [indicator_of_notMem h, mul_zero, zero_add, mul_comm]
    rw [mem_ball_zero_iff, not_lt] at h
    exact mul_le_mul_of_nonneg_right (norm_kernel_le_of_le ha hu hr h) (norm_nonneg _)

theorem velocity_integrable (ha : 0 < α) (hu : α < 1) (f : Data) (x : E) :
    Integrable (fun y => f y • kernel α (x - y)) := by
  have hi := ((kernelNear_integrable ha hu 1).comp_sub_left x).const_mul
    (SchwartzMap.seminorm ℝ 0 0 f)
  have hj := (f.integrable (μ := volume)).norm.const_mul
    (α * rieszConstant α * (1 : ℝ) ^ (-(1 + α)))
  exact (hi.add hj).mono'
    (f.continuous.measurable.smul
      ((measurable_kernel α).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall (velocity_majorant ha hu zero_lt_one f (f.norm_le_seminorm ℝ) x))

/-- Real-space realization of the velocity on the plane. -/
def velocity (α : ℝ) (f : Data) (x : E) : E := ∫ y, f y • kernel α (x - y)

theorem velocity_law (ha : 0 < α) (hu : α < 1) (f : Data) : Law α f (velocity α f) :=
  fun x => ⟨velocity_integrable ha hu f x, rfl⟩

theorem Law.eq_velocity {f : Data} {u : E → E} (h : Law α f u) :
    u = velocity α f := funext fun x => (h x).2

theorem law_iff (ha : 0 < α) (hu : α < 1) (f : Data) (u : E → E) :
    Law α f u ↔ u = velocity α f :=
  ⟨Law.eq_velocity, fun h => h.symm ▸ velocity_law ha hu f⟩

/-- An arbitrary splitting radius, with no dependence on the observation point. -/
theorem norm_velocity_le_split (ha : 0 < α) (hu : α < 1) {r : ℝ} (hr : 0 < r)
    (f : Data) {M : ℝ} (hM : ∀ y : E, ‖f y‖ ≤ M) (x : E) :
    ‖velocity α f x‖ ≤ M * (∫ z, kernelNear α r z) +
      (α * rieszConstant α * r ^ (-(1 + α))) * ∫ y, ‖f y‖ := by
  have hi := ((kernelNear_integrable ha hu r).comp_sub_left x).const_mul M
  have hj := (f.integrable (μ := volume)).norm.const_mul
    (α * rieszConstant α * r ^ (-(1 + α)))
  refine (norm_integral_le_of_norm_le (hi.add hj)
    (Eventually.of_forall (velocity_majorant ha hu hr f hM x))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (kernelNear α r) volume x]

def velocityConstant (α : ℝ) : ℝ :=
  (∫ z, kernelNear α 1 z) + α * rieszConstant α

theorem kernelNear_mass_nonneg (α r : ℝ) : 0 ≤ ∫ z, kernelNear α r z :=
  integral_nonneg fun _ => indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem velocityConstant_pos (ha : 0 < α) (hu : α < 1) : 0 < velocityConstant α :=
  add_pos_of_nonneg_of_pos (kernelNear_mass_nonneg α 1) (mul_pos ha (rieszConstant_pos ha hu))

theorem norm_velocity_le (ha : 0 < α) (hu : α < 1) (f : Data) {M : ℝ}
    (hM : ∀ y : E, ‖f y‖ ≤ M) (x : E) :
    ‖velocity α f x‖ ≤ velocityConstant α * (M + ∫ y, ‖f y‖) := by
  refine (norm_velocity_le_split ha hu zero_lt_one f hM x).trans ?_
  rw [Real.one_rpow, mul_one, velocityConstant, add_mul, mul_add, mul_add]
  have hm := (norm_nonneg _).trans (hM 0)
  have hi : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ => norm_nonneg _)
  linarith [mul_nonneg (kernelNear_mass_nonneg α 1) hi,
    mul_nonneg (mul_pos ha (rieszConstant_pos ha hu)).le hm]

/-- Exact near mass scaling, including the area factor from the plane. -/
theorem kernelNear_mass_scale (ha : 0 < α) (hu : α < 1) {r : ℝ} (hr : 0 < r) :
    (∫ z, kernelNear α r z) = r ^ (1 - α) * (∫ z, kernelNear α 1 z) := by
  have he : kernelNear α r = fun x => r ^ (-(1 + α)) * kernelNear α 1 (r⁻¹ • x) := by
    funext x
    obtain ⟨y, rfl⟩ : ∃ y : E, x = r • y := ⟨r⁻¹ • x, (smul_inv_smul₀ hr.ne' x).symm⟩
    have hb : r • y ∈ ball (0 : E) r ↔ y ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
        mul_lt_iff_lt_one_right hr]
    rw [inv_smul_smul₀ hr.ne', kernelNear, kernelNear]
    by_cases hy : y ∈ ball (0 : E) 1
    · rw [indicator_of_mem (hb.mpr hy), indicator_of_mem hy, norm_kernel ha hu,
        norm_kernel ha hu, norm_smul, Real.norm_of_nonneg hr.le,
        Real.mul_rpow hr.le (norm_nonneg _)]
      ring
    · rw [indicator_of_notMem (hb.not.mpr hy), indicator_of_notMem hy, mul_zero]
  rw [he, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (kernelNear α 1) hr.le, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_two, ← Real.rpow_add hr, show -(1 + α) + 2 = 1 - α by ring]

private theorem velocity_balance {M B : ℝ} (hM : 0 < M) (hB : 0 < B) (α : ℝ) :
    M * Real.sqrt (B/M) ^ (1 - α) = M ^ ((1 + α) / 2) * B ^ ((1 - α) / 2) ∧
    Real.sqrt (B/M) ^ (-(1 + α)) * B = M * Real.sqrt (B/M) ^ (1 - α) := by
  have hpos := div_pos hB hM
  constructor
  · have hm : M ^ ((1 + α) / 2) * M ^ ((1 - α) / 2) = M := by
      rw [← Real.rpow_add hM, show (1 + α) / 2 + (1 - α) / 2 = 1 by ring, Real.rpow_one]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le, show 1 / 2 * (1 - α) = (1 - α) / 2 by ring,
      Real.div_rpow hB.le hM.le, ← mul_div_assoc, div_eq_iff (Real.rpow_pos_of_pos hM _).ne']
    exact (congrArg (fun u => u * B ^ ((1 - α) / 2)) hm.symm).trans (by ring)
  · have he : Real.sqrt (B / M) ^ (1 - α) =
        Real.sqrt (B / M) ^ (-(1 + α)) * (B / M) := by
      rw [show 1 - α = -(1 + α) + 2 by ring, Real.rpow_add (Real.sqrt_pos.mpr hpos),
        Real.rpow_two, Real.sq_sqrt hpos.le]
    rw [he]
    field_simp

/-- The optimized mass and amplitude estimate. The proof treats zero mass
and zero amplitude separately before choosing the splitting radius. -/
theorem norm_velocity_le_interpolation (ha : 0 < α) (hu : α < 1) (f : Data) {M : ℝ}
    (hM : ∀ y : E, ‖f y‖ ≤ M) (x : E) :
    ‖velocity α f x‖ ≤ velocityConstant α * M ^ ((1 + α) / 2) *
      (∫ y, ‖f y‖) ^ ((1 - α) / 2) := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hc := velocityConstant_pos ha hu
  rcases hb.eq_or_lt with hzero | hb'
  · have hz := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
      (f.integrable (μ := volume)).norm).mp hzero.symm
    have hv : velocity α f x = 0 := by
      rw [velocity, ← integral_zero E E (μ := volume)]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      rw [norm_eq_zero.mp hy, zero_smul]
    rw [hv, norm_zero]
    exact mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hm _)) (Real.rpow_nonneg hb _)
  have hm' : 0 < M := by
    rcases hm.eq_or_lt with hz | h
    · have he : (fun y => ‖f y‖) = (fun _ : E => (0 : ℝ)) :=
        funext fun y => le_antisymm ((hM y).trans hz.ge) (norm_nonneg _)
      rw [he, integral_zero] at hb'
      exact (lt_irrefl _ hb').elim
    · exact h
  let r := Real.sqrt ((∫ y, ‖f y‖) / M)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hb' hm')
  obtain ⟨he, he'⟩ := velocity_balance hm' hb' α
  refine (norm_velocity_le_split ha hu hr f hM x).trans_eq ?_
  rw [kernelNear_mass_scale ha hu hr, velocityConstant, mul_assoc (α * rieszConstant α),
    he', ← mul_assoc M, he]
  ring

end Gsqg.Plane
