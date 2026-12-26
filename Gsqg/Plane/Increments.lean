module

public import Gsqg.Plane.Kernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Centered planar velocities

The difference of translated kernels is integrable on the whole plane. This
gives a velocity increment for arbitrary bounded measurable scalars, with no
decay or moment assumptions. The increment of a constant is both additive
and homogeneous of degree `1 - α`, so it vanishes.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane

variable {α : ℝ}

private theorem radial_factor_sub_le (ha : 0 < α) (hu : α < 1)
    {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    ‖a ^ (-(2 + α)) - b ^ (-(2 + α))‖ * b ≤
      3 * b ^ (-(2 + α)) * (a - b) := by
  let p := -(2 + α)
  have hd (t : ℝ) (ht : t ∈ Ici b) :
      HasDerivAt (fun u : ℝ => u ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')
  have hn (t : ℝ) (ht : t ∈ Ici b) :
      ‖deriv (fun u : ℝ => u ^ p) t‖ ≤ 3 * b ^ (p - 1) := by
    rw [(hd t ht).deriv, norm_mul, Real.norm_of_nonneg
      (Real.rpow_nonneg (hb.le.trans ht) _)]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hb ht ?_) (Real.rpow_nonneg (hb.le.trans ht) _) (by norm_num)
    · rw [Real.norm_eq_abs, abs_le]
      unfold p
      constructor <;> linarith
    · unfold p
      linarith
  have hl := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hn (convex_Ici b) (show b ∈ Ici b from le_rfl) (show a ∈ Ici b from hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hl
  refine (mul_le_mul_of_nonneg_right hl hb.le).trans_eq ?_
  have he : b ^ (p - 1) * b = b ^ p := by
    rw [← Real.rpow_add_one hb.ne', sub_add_cancel]
  change 3 * b ^ (p - 1) * (a - b) * b = 3 * b ^ p * (a - b)
  rw [← he]
  ring

private theorem norm_kernel_sub_le_ordered (ha : 0 < α) (hu : α < 1)
    {x y : E} (hy : 0 < ‖y‖) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖kernel α x - kernel α y‖ ≤ 4 * α * rieszConstant α * ‖y‖ ^ (-(2 + α)) * ‖x - y‖ := by
  let p := -(2 + α)
  have he : kernel α x - kernel α y =
      (-α * rieszConstant α) •
      (‖x‖ ^ p • (rot x - rot y) + (‖x‖ ^ p - ‖y‖ ^ p) • rot y) := by
    rw [kernel, kernel, show -2 - α = p by unfold p; ring, smul_sub, sub_smul,
      sub_add_sub_cancel, smul_sub, smul_smul, smul_smul]
  have hc := rieszConstant_pos ha hu
  have hs : ‖rot x - rot y‖ = ‖x - y‖ := by
    change ‖rotLI x - rotLI y‖ = _
    rw [← map_sub, rotLI.norm_map]
  rw [he, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hc.le]
  have h1 : ‖‖x‖ ^ p • (rot x - rot y)‖ ≤ ‖y‖ ^ p * ‖x - y‖ := by
    rw [norm_smul, hs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hy hxy (by unfold p; linarith)) (norm_nonneg _)
  have h2 : ‖(‖x‖ ^ p - ‖y‖ ^ p) • rot y‖ ≤ 3 * ‖y‖ ^ p * ‖x - y‖ := by
    rw [norm_smul, norm_rot]
    exact (radial_factor_sub_le ha hu hy hxy).trans
      (mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) (by positivity))
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
    (mul_pos ha hc).le).trans_eq ?_
  unfold p
  ring

/-- A bound for two points outside a disk, even if their segment crosses zero. -/
theorem norm_kernel_sub_le (ha : 0 < α) (hu : α < 1) {r : ℝ} (hr : 0 < r)
    {x y : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖kernel α x - kernel α y‖ ≤ 4 * α * rieszConstant α * r ^ (-(2 + α)) * ‖x - y‖ := by
  have hc := rieszConstant_pos ha hu
  rcases le_total ‖y‖ ‖x‖ with h | h
  · refine (norm_kernel_sub_le_ordered ha hu (hr.trans_le hy) h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hy (by linarith)) (by positivity)) (norm_nonneg _)
  · rw [norm_sub_rev, norm_sub_rev x]
    refine (norm_kernel_sub_le_ordered ha hu (hr.trans_le hx) h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hx (by linarith)) (by positivity)) (norm_nonneg _)

/-- Radial majorant for the derivative outside the disk. -/
def kernelTail (α r : ℝ) (z : E) : ℝ :=
  (Ioi r).indicator (fun t => t ^ (-(2 + α))) ‖z‖

theorem kernelTail_nonneg (α r : ℝ) (z : E) : 0 ≤ kernelTail α r z := by
  rw [kernelTail, indicator]
  split <;> positivity

theorem kernelNear_nonneg (α r : ℝ) (z : E) : 0 ≤ kernelNear α r z :=
  indicator_nonneg (fun _ _ => norm_nonneg _) z

def tailConstant (α : ℝ) : ℝ := 2 * (volume : Measure E).real (ball 0 1) / α

theorem tailConstant_nonneg (ha : 0 < α) : 0 ≤ tailConstant α :=
  div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) ha.le

private theorem tail_radial_eq (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => t * (Ioi r).indicator (fun t => t ^ (-(2 + α))) t) =
      (Ioi r).indicator (fun t => t ^ (-(1 + α))) := by
  funext t
  by_cases ht : t ∈ Ioi r
  · rw [indicator_of_mem ht, indicator_of_mem ht, mul_comm,
      ← Real.rpow_add_one (hr.trans ht).ne', show -(2 + α) + 1 = -(1 + α) by ring]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]

theorem kernelTail_integrable (ha : 0 < α) {r : ℝ} (hr : 0 < r) :
    Integrable (kernelTail α r) := by
  unfold kernelTail
  rw [integrable_fun_norm_addHaar]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul]
  rw [tail_radial_eq α hr, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    Ioi_inter_Ioi, max_eq_left hr.le]
  exact integrableOn_Ioi_rpow_of_lt (by linarith) hr

theorem kernelTail_mass (ha : 0 < α) {r : ℝ} (hr : 0 < r) :
    (∫ z, kernelTail α r z) = tailConstant α * r ^ (-α) := by
  unfold kernelTail
  rw [integral_fun_norm_addHaar]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul]
  rw [tail_radial_eq α hr, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    max_eq_right hr.le, integral_Ioi_rpow_of_lt (by linarith) hr,
    show -(1 + α) + 1 = -α by ring, tailConstant]
  simp only [two_smul]
  ring

def incrementFarConstant (α : ℝ) : ℝ :=
  4 * α * rieszConstant α * (1 / 2 : ℝ) ^ (-(2 + α))

theorem incrementFarConstant_pos (ha : 0 < α) (hu : α < 1) :
    0 < incrementFarConstant α := by
  have hc := rieszConstant_pos ha hu
  unfold incrementFarConstant
  positivity

theorem norm_kernel_sub_le_far (ha : 0 < α) (hu : α < 1)
    {x y : E} (h : 2 * ‖x - y‖ < ‖y‖) :
    ‖kernel α x - kernel α y‖ ≤ incrementFarConstant α * ‖x - y‖ * ‖y‖ ^ (-(2 + α)) := by
  have hy : 0 < ‖y‖ := (by positivity : 0 ≤ 2 * ‖x - y‖).trans_lt h
  have hxy := norm_sub_norm_le y x
  rw [norm_sub_rev] at hxy
  refine (norm_kernel_sub_le ha hu (show 0 < 1 / 2 * ‖y‖ by positivity)
    (x := x) (y := y) (by linarith) (by linarith)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hy.le, incrementFarConstant]
  ring

def kernelIncrement (α : ℝ) (x y z : E) : E := kernel α (x - z) - kernel α (y - z)

theorem measurable_kernelIncrement (α : ℝ) (x y : E) :
    Measurable (kernelIncrement α x y) :=
  ((measurable_kernel α).comp (measurable_const.sub measurable_id)).sub
    ((measurable_kernel α).comp (measurable_const.sub measurable_id))

private theorem kernelIncrement_majorant (ha : 0 < α) (hu : α < 1)
    {x y : E} (hne : x ≠ y) (z : E) :
    ‖kernelIncrement α x y z‖ ≤
      kernelNear α (4 * ‖x - y‖) (x - z) + kernelNear α (4 * ‖x - y‖) (y - z) +
      incrementFarConstant α * ‖x - y‖ * kernelTail α ‖x - y‖ (y - z) := by
  have hp := norm_sub_pos_iff.mpr hne
  have he : x - z - (y - z) = x - y := sub_sub_sub_cancel_right x y z
  unfold kernelIncrement
  rcases lt_or_ge (2 * ‖x - y‖) ‖y - z‖ with h | h
  · have hl := norm_kernel_sub_le_far ha hu (x := x - z) (y := y - z) (by rw [he]; exact h)
    rw [he] at hl
    rw [kernelTail, indicator_of_mem (show ‖y - z‖ ∈ Ioi ‖x - y‖ from by
      rw [mem_Ioi]; linarith)]
    exact hl.trans (le_add_of_nonneg_left
      (add_nonneg (kernelNear_nonneg _ _ _) (kernelNear_nonneg _ _ _)))
  · have hx := norm_sub_norm_le (x - z) (y - z)
    rw [he] at hx
    have h1 : x - z ∈ ball (0 : E) (4 * ‖x - y‖) := by rw [mem_ball_zero_iff]; linarith
    have h2 : y - z ∈ ball (0 : E) (4 * ‖x - y‖) := by rw [mem_ball_zero_iff]; linarith
    rw [kernelNear, indicator_of_mem h1, indicator_of_mem h2]
    exact (norm_sub_le _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_pos (incrementFarConstant_pos ha hu) hp).le (kernelTail_nonneg _ _ _)))

def incrementConstant (α : ℝ) : ℝ :=
  2 * (4 : ℝ) ^ (1 - α) * (∫ z, kernelNear α 1 z) +
    incrementFarConstant α * tailConstant α

theorem incrementConstant_nonneg (ha : 0 < α) (hu : α < 1) : 0 ≤ incrementConstant α :=
  add_nonneg (mul_nonneg (by positivity) (kernelNear_mass_nonneg _ _))
    (mul_nonneg (incrementFarConstant_pos ha hu).le (tailConstant_nonneg ha))

theorem kernelIncrement_integrable (ha : 0 < α) (hu : α < 1) (x y : E) :
    Integrable (kernelIncrement α x y) := by
  rcases eq_or_ne x y with rfl | hne
  · unfold kernelIncrement; simp
  have hi := kernelNear_integrable ha hu (4 * ‖x - y‖)
  have hj := ((kernelTail_integrable ha (norm_sub_pos_iff.mpr hne)).comp_sub_left y).const_mul
    (incrementFarConstant α * ‖x - y‖)
  exact (((hi.comp_sub_left x).add (hi.comp_sub_left y)).add hj).mono'
    (measurable_kernelIncrement α x y).aestronglyMeasurable
    (Eventually.of_forall (kernelIncrement_majorant ha hu hne))

theorem integral_norm_kernelIncrement_le (ha : 0 < α) (hu : α < 1) (x y : E) :
    (∫ z, ‖kernelIncrement α x y z‖) ≤ incrementConstant α * ‖x - y‖ ^ (1 - α) := by
  rcases eq_or_ne x y with rfl | hne
  · simp [kernelIncrement, Real.zero_rpow (sub_pos.mpr hu).ne']
  have hp := norm_sub_pos_iff.mpr hne
  have hi := kernelNear_integrable ha hu (4 * ‖x - y‖)
  have hj := ((kernelTail_integrable ha hp).comp_sub_left y).const_mul
    (incrementFarConstant α * ‖x - y‖)
  have hk := kernelIncrement_integrable ha hu x y
  refine (integral_mono hk.norm (((hi.comp_sub_left x).add (hi.comp_sub_left y)).add hj)
    (kernelIncrement_majorant ha hu hne)).trans_eq ?_
  simp only [Pi.add_apply]
  have hij : Integrable (fun z => kernelNear α (4 * ‖x - y‖) (x - z) +
      kernelNear α (4 * ‖x - y‖) (y - z)) := (hi.comp_sub_left x).add (hi.comp_sub_left y)
  rw [integral_add hij hj,
    integral_add (hi.comp_sub_left x) (hi.comp_sub_left y), integral_const_mul,
    integral_sub_left_eq_self (kernelNear α _) volume x,
    integral_sub_left_eq_self (kernelNear α _) volume y,
    integral_sub_left_eq_self (kernelTail α _) volume y,
    kernelNear_mass_scale ha hu (show 0 < 4 * ‖x - y‖ by positivity), kernelTail_mass ha hp,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hp.le, incrementConstant]
  have he : ‖x - y‖ ^ (1 - α) = ‖x - y‖ ^ (-α) * ‖x - y‖ := by
    rw [← Real.rpow_add_one hp.ne', show -α + 1 = 1 - α by ring]
  rw [he]
  ring

/-- Differentiate after translation in the bounded-data theory below.
Here all singularities are locally integrable before taking derivatives. -/
theorem smul_kernelIncrement_integrable (ha : 0 < α) (hu : α < 1)
    {h : E → ℝ} (hm : Measurable h) {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) (x y : E) :
    Integrable (fun z => h z • kernelIncrement α x y z) := by
  refine ((kernelIncrement_integrable ha hu x y).norm.const_mul M).mono'
    (hm.smul (measurable_kernelIncrement α x y)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

/-- The subtraction takes place inside the integral, so a bounded measurable
scalar need not decay at infinity. -/
def centeredVelocity (α : ℝ) (h : E → ℝ) (x : E) : E :=
  ∫ z, h z • kernelIncrement α x 0 z

@[simp] theorem centeredVelocity_zero (α : ℝ) (h : E → ℝ) : centeredVelocity α h 0 = 0 := by
  simp [centeredVelocity, kernelIncrement]

theorem centeredVelocity_sub (ha : 0 < α) (hu : α < 1)
    {h : E → ℝ} (hm : Measurable h) {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) (x y : E) :
    centeredVelocity α h x - centeredVelocity α h y =
      ∫ z, h z • kernelIncrement α x y z := by
  unfold centeredVelocity
  rw [← integral_sub (smul_kernelIncrement_integrable ha hu hm hb x 0)
    (smul_kernelIncrement_integrable ha hu hm hb y 0)]
  simp only [kernelIncrement, ← smul_sub, sub_sub_sub_cancel_right]

theorem norm_centeredVelocity_sub_le (ha : 0 < α) (hu : α < 1)
    {h : E → ℝ} (hm : Measurable h) {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) (x y : E) :
    ‖centeredVelocity α h x - centeredVelocity α h y‖ ≤
      incrementConstant α * M * ‖x - y‖ ^ (1 - α) := by
  rw [centeredVelocity_sub ha hu hm hb]
  refine (norm_integral_le_of_norm_le ((kernelIncrement_integrable ha hu x y).norm.const_mul M)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
  · rw [integral_const_mul, mul_comm (incrementConstant _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_norm_kernelIncrement_le ha hu x y)
      ((norm_nonneg _).trans (hb 0))

theorem norm_centeredVelocity_le (ha : 0 < α) (hu : α < 1)
    {h : E → ℝ} (hm : Measurable h) {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) (x : E) :
    ‖centeredVelocity α h x‖ ≤ incrementConstant α * M * ‖x‖ ^ (1 - α) := by
  simpa using norm_centeredVelocity_sub_le ha hu hm hb x 0

theorem centeredVelocity_schwartz (ha : 0 < α) (hu : α < 1) (f : Data) (x : E) :
    centeredVelocity α f x = velocity α f x - velocity α f 0 := by
  unfold centeredVelocity velocity
  rw [← integral_sub (velocity_integrable ha hu f x) (velocity_integrable ha hu f 0)]
  simp only [kernelIncrement, smul_sub]

theorem norm_velocity_sub_le (ha : 0 < α) (hu : α < 1)
    (f : Data) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) (x y : E) :
    ‖velocity α f x - velocity α f y‖ ≤
      incrementConstant α * M * ‖x - y‖ ^ (1 - α) := by
  simpa only [centeredVelocity_schwartz ha hu f, sub_sub_sub_cancel_right] using
    norm_centeredVelocity_sub_le ha hu f.continuous.measurable hb x y

/-- Positive dilations of the real-space kernel. -/
theorem kernel_pos_smul (α : ℝ) {r : ℝ} (hr : 0 < r) (x : E) :
    kernel α (r • x) = r ^ (-(1 + α)) • kernel α x := by
  rw [kernel, kernel, rot_smul, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), smul_smul, smul_smul,
    show -(1 + α) = -2 - α + 1 by ring, Real.rpow_add_one hr.ne']
  congr 1
  ring

theorem integral_kernelIncrement_smul (α : ℝ) {r : ℝ} (hr : 0 < r) (x y : E) :
    (∫ z, kernelIncrement α (r • x) (r • y) z) =
      r ^ (1 - α) • (∫ z, kernelIncrement α x y z) := by
  have he : kernelIncrement α (r • x) (r • y) =
      fun z => r ^ (-(1 + α)) • kernelIncrement α x y (r⁻¹ • z) := by
    funext z
    obtain ⟨u, rfl⟩ : ∃ u : E, z = r • u := ⟨r⁻¹ • z, (smul_inv_smul₀ hr.ne' z).symm⟩
    unfold kernelIncrement
    rw [inv_smul_smul₀ hr.ne', ← smul_sub r, ← smul_sub r,
      kernel_pos_smul α hr, kernel_pos_smul α hr, smul_sub]
  rw [he, integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume
    (kernelIncrement α x y) hr.le, finrank_euclideanSpace_fin, smul_smul, ← Real.rpow_two,
    ← Real.rpow_add hr, show -(1 + α) + 2 = 1 - α by ring]

/-- For constant density the integral is additive under translations.
Comparing its values at `x` and `2 • x` proves exact cancellation. -/
theorem integral_kernelIncrement_eq_zero (ha : 0 < α) (hu : α < 1) (x y : E) :
    (∫ z, kernelIncrement α x y z) = 0 := by
  have he (w : E) : (∫ z, kernelIncrement α (x + w) (y + w) z) =
      (∫ z, kernelIncrement α x y z) := by
    rw [← integral_add_right_eq_self (kernelIncrement α (x + w) (y + w)) w]
    simp only [kernelIncrement, add_sub_add_right_eq_sub]
  have hd : (∫ z, kernelIncrement α ((2 : ℝ) • x) ((2 : ℝ) • y) z) =
      (2 : ℝ) • (∫ z, kernelIncrement α x y z) := by
    rw [two_smul, two_smul, two_smul]
    conv_rhs =>
      lhs; rw [← he x]
    conv_rhs =>
      rhs; rw [← he y]
    rw [← integral_add (kernelIncrement_integrable ha hu (x + x) (y + x))
      (kernelIncrement_integrable ha hu (x + y) (y + y)), add_comm y x]
    simp only [kernelIncrement, sub_add_sub_cancel]
  have hm : (2 : ℝ) ^ (1 - α) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (show 1 - α < 1 by linarith)
  rw [integral_kernelIncrement_smul α (by norm_num : (0 : ℝ) < 2)] at hd
  exact (smul_eq_zero.mp (show ((2 : ℝ) ^ (1 - α) - 2) •
    (∫ z, kernelIncrement α x y z) = 0 from by rw [sub_smul, hd, sub_self])).resolve_left
      (sub_ne_zero.mpr hm.ne)

theorem centeredVelocity_const (ha : 0 < α) (hu : α < 1) (c : ℝ) (x : E) :
    centeredVelocity α (fun _ => c) x = 0 := by
  rw [centeredVelocity, integral_smul, integral_kernelIncrement_eq_zero ha hu, smul_zero]

theorem centeredVelocity_add_const (ha : 0 < α) (hu : α < 1)
    {h : E → ℝ} (hm : Measurable h) {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) (c : ℝ) :
    centeredVelocity α (fun z => h z + c) = centeredVelocity α h := by
  funext x
  have hi : Integrable (fun z => c • kernelIncrement α x 0 z) :=
    (kernelIncrement_integrable ha hu x 0).smul c
  simp only [centeredVelocity, add_smul]
  rw [integral_add (smul_kernelIncrement_integrable ha hu hm hb x 0) hi,
    integral_smul, integral_kernelIncrement_eq_zero ha hu, smul_zero, add_zero]

theorem centeredVelocity_schwartz_add_const (ha : 0 < α) (hu : α < 1)
    (f : Data) (c : ℝ) (x : E) :
    centeredVelocity α (fun z => f z + c) x = velocity α f x - velocity α f 0 := by
  rw [centeredVelocity_add_const ha hu f.continuous.measurable (f.norm_le_seminorm ℝ) c,
    centeredVelocity_schwartz ha hu f]

/-- Centering the density at the base point makes its local cancellation
explicit in a difference quotient. -/
theorem centeredVelocity_sub_translate (ha : 0 < α) (hu : α < 1)
    {h : E → ℝ} (hm : Measurable h) {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) (x u : E) :
    centeredVelocity α h (x + u) - centeredVelocity α h x =
      ∫ z, (h (x - z) - h x) • (kernel α (z + u) - kernel α z) := by
  have hs : ∀ z, ‖h z + -h x‖ ≤ M + M := fun z =>
    (norm_add_le _ _).trans (add_le_add (hb _) ((norm_neg _).trans_le (hb _)))
  rw [← centeredVelocity_add_const ha hu hm hb (-h x),
    centeredVelocity_sub ha hu (h := fun z => h z + -h x) (hm.add measurable_const) hs,
    ← integral_sub_left_eq_self (fun z => (h z + -h x) • kernelIncrement α (x + u) x z) volume x]
  simp only [kernelIncrement, sub_sub_cancel, ← sub_eq_add_neg,
    show ∀ z : E, x + u - (x - z) = z + u by intro z; abel]


end Gsqg.Plane
