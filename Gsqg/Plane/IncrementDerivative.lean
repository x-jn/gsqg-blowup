module

public import Gsqg.Plane.DerivativeWeight
public import Gsqg.Plane.KernelDerivative

/-!
# The derivative of a centered planar velocity

We subtract the density at the observation point before taking difference
quotients. A fixed integrable majorant bounds the quotients off a shrinking
disk. On the disk their excess is controlled by the kernel increment in
`L¹`, which tends to zero. In particular, the density need only satisfy a
Lipschitz bound relative to the point where the derivative is taken.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology NNReal

namespace Gsqg.Plane

variable {α M L : ℝ} {x : E} {h : E → ℝ}

theorem norm_fderiv_kernel_le (ha : 0 < α) (hu : α < 1) {z : E} (hz : z ≠ 0) :
    ‖fderiv ℝ (kernel α) z‖ ≤ incrementFarConstant α * ‖z‖ ^ (-(2 + α)) := by
  have hc := incrementFarConstant_pos ha hu
  have hd := ((kernel_smooth_off_zero α hz).differentiableAt (by simp)).hasFDerivAt
  apply hd.le_of_lip' (by positivity)
  filter_upwards [ball_mem_nhds z (half_pos (norm_pos_iff.mpr hz))] with y hy
  rw [mem_ball, dist_eq_norm] at hy
  rw [mul_right_comm]
  exact norm_kernel_sub_le_far ha hu (x := y) (y := z) (by linarith)

/-- The singular integral determining the Fréchet derivative. -/
def centeredDerivative (α : ℝ) (h : E → ℝ) (x : E) : E →L[ℝ] E :=
  ∫ z, (h (x - z) - h x) • fderiv ℝ (kernel α) z

private theorem density_shift_bound (hb : ∀ z, ‖h z‖ ≤ M)
    (hl : ∀ y, ‖h y - h x‖ ≤ L * ‖y - x‖) (z : E) :
    ‖h (x - z) - h x‖ ≤ min (2 * M) (L * ‖z‖) := by
  apply le_min
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  · simpa only [sub_right_comm x z x, sub_self, zero_sub, norm_neg] using hl (x - z)

theorem centeredDerivative_majorant (ha : 0 < α) (hu : α < 1) (hb : ∀ z, ‖h z‖ ≤ M)
    (hl : ∀ y, ‖h y - h x‖ ≤ L * ‖y - x‖) (z : E) :
    ‖(h (x - z) - h x) • fderiv ℝ (kernel α) z‖ ≤
      incrementFarConstant α * derivativeWeight α (2 * M) L z := by
  have hc := incrementFarConstant_pos ha hu
  have hδ := density_shift_bound hb hl z
  rw [norm_smul, derivativeWeight]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [sub_zero, sub_self, norm_zero, zero_mul]
    exact mul_nonneg hc.le (mul_nonneg ((norm_nonneg _).trans hδ) (by positivity))
  refine (mul_le_mul hδ (norm_fderiv_kernel_le ha hu hz) (norm_nonneg _)
    ((norm_nonneg _).trans hδ)).trans_eq ?_
  ring

theorem centeredDerivative_integrable (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) (hL : 0 ≤ L)
    (hl : ∀ y, ‖h y - h x‖ ≤ L * ‖y - x‖) :
    Integrable (fun z => (h (x - z) - h x) • fderiv ℝ (kernel α) z) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hi := (derivativeWeight_integrable ha hu (show 0 ≤ 2 * M by positivity) hL).const_mul
    (incrementFarConstant α)
  exact hi.mono' ((((hm.comp (measurable_const.sub measurable_id)).sub measurable_const).smul
    (measurable_fderiv ℝ _)).aestronglyMeasurable)
    (Eventually.of_forall (centeredDerivative_majorant ha hu hb hl))

def gradientConstant (α : ℝ) : ℝ :=
  incrementFarConstant α * derivativeWeightConstant α * (2 : ℝ) ^ (1 - α)

theorem gradientConstant_nonneg (ha : 0 < α) (hu : α < 1) : 0 ≤ gradientConstant α :=
  mul_nonneg (mul_nonneg (incrementFarConstant_pos ha hu).le
    (derivativeWeightConstant_nonneg ha hu)) (by positivity)

theorem norm_centeredDerivative_le (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) (hL : 0 ≤ L)
    (hl : ∀ y, ‖h y - h x‖ ≤ L * ‖y - x‖) :
    ‖centeredDerivative α h x‖ ≤ gradientConstant α * M ^ (1 - α) * L ^ α := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hp : 0 ≤ 2 * M := by positivity
  have hi := (derivativeWeight_integrable ha hu hp hL).const_mul (incrementFarConstant α)
  unfold centeredDerivative
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (centeredDerivative_integrable ha hu hm hb hL hl).norm hi
    (centeredDerivative_majorant ha hu hb hl)).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_derivativeWeight_le ha hu hp hL)
    (incrementFarConstant_pos ha hu).le).trans_eq ?_
  rw [Real.mul_rpow zero_le_two hM, gradientConstant]
  ring

private def shiftedKernel (α : ℝ) (u z : E) : E := kernel α (z + u) - kernel α z

private theorem shiftedKernel_eq (α : ℝ) (u : E) :
    shiftedKernel α u = fun z => kernelIncrement α u 0 (0 - z) := by
  funext z
  simp only [shiftedKernel, kernelIncrement, zero_sub, sub_neg_eq_add, add_comm, add_zero]

private theorem shiftedKernel_integrable (ha : 0 < α) (hu : α < 1) (u : E) :
    Integrable (shiftedKernel α u) := by
  rw [shiftedKernel_eq]
  exact (kernelIncrement_integrable ha hu u 0).comp_sub_left 0

private theorem shiftedKernel_integral_le (ha : 0 < α) (hu : α < 1) (u : E) :
    (∫ z, ‖shiftedKernel α u z‖) ≤ incrementConstant α * ‖u‖ ^ (1 - α) := by
  rw [shiftedKernel_eq, integral_sub_left_eq_self (fun z => ‖kernelIncrement α u 0 z‖) volume 0]
  simpa only [sub_zero] using integral_norm_kernelIncrement_le ha hu u 0

private theorem shiftedKernel_smul_integrable (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) (x u : E) :
    Integrable (fun z => (h (x - z) - h x) • shiftedKernel α u z) := by
  have hi := shiftedKernel_integrable ha hu u
  refine (hi.norm.const_mul (M + M)).mono'
    (((hm.comp (measurable_const.sub measurable_id)).sub measurable_const).aestronglyMeasurable.smul
      hi.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
    (norm_nonneg _)

/-- Normalized, pointwise Taylor remainder at the kernel level. -/
private def scaledError (α : ℝ) (h : E → ℝ) (x u z : E) : ℝ :=
  ‖u‖⁻¹ * ‖(h (x - z) - h x) • shiftedKernel α u z -
    ((h (x - z) - h x) • fderiv ℝ (kernel α) z) u‖

private theorem scaledError_tendsto (α : ℝ) (h : E → ℝ) (x z : E) :
    Tendsto (fun u => scaledError α h x u z) (𝓝 0) (𝓝 0) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [scaledError]
  have hd := hasFDerivAt_iff_tendsto.mp
    ((kernel_smooth_off_zero α hz).differentiableAt (by simp)).hasFDerivAt
  have ht : Tendsto (fun u : E => z + u) (𝓝 0) (𝓝 z) := by
    have ht : Tendsto (fun u : E => z + u) (𝓝 0) (𝓝 (z + 0)) :=
      (continuous_const.add continuous_id : Continuous (fun u : E => z + u)).tendsto 0
    rw [add_zero z] at ht
    exact ht
  have he (u : E) : ((h (x - z) - h x) • fderiv ℝ (kernel α) z) u =
      (h (x - z) - h x) • (fderiv ℝ (kernel α) z u) := rfl
  simpa only [scaledError, he, ← smul_sub, norm_smul,
    mul_left_comm ‖_‖⁻¹, Function.comp_apply, add_sub_cancel_left, shiftedKernel,
    mul_zero] using (hd.comp ht).const_mul ‖h (x - z) - h x‖

private theorem scaledError_le (ha : 0 < α) (hu : α < 1) (hb : ∀ z, ‖h z‖ ≤ M)
    (hL : 0 ≤ L) (hl : ∀ y, ‖h y - h x‖ ≤ L * ‖y - x‖) (u z : E) :
    scaledError α h x u z ≤
      2 * incrementFarConstant α * derivativeWeight α (2 * M) L z +
      2 * L * ‖shiftedKernel α u z‖ := by
  let W := incrementFarConstant α * derivativeWeight α (2 * M) L z
  let d := h (x - z) - h x
  have hd := density_shift_bound hb hl z
  have h₀ := centeredDerivative_majorant ha hu hb hl z
  have hw : 0 ≤ W := (norm_nonneg _).trans h₀
  have hd' : ‖d • shiftedKernel α u z‖ ≤
      ‖u‖ * (W + 2 * L * ‖shiftedKernel α u z‖) := by
    rw [norm_smul, mul_add]
    rcases lt_or_ge (2 * ‖u‖) ‖z‖ with hz | hz
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have ht := norm_kernel_sub_le_far ha hu (x := z + u) (y := z)
        (by rw [add_sub_cancel_left]; exact hz)
      rw [add_sub_cancel_left] at ht
      refine (mul_le_mul hd ht (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq ?_
      unfold W derivativeWeight
      ring
    · refine le_add_of_nonneg_of_le (mul_nonneg (norm_nonneg _) hw) ?_
      have h1 := (le_min_iff.mp hd).2.trans (mul_le_mul_of_nonneg_left hz hL)
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
  have he : ‖((d • fderiv ℝ (kernel α) z) u)‖ ≤ W * ‖u‖ :=
    ((d • fderiv ℝ (kernel α) z).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
  rw [scaledError]
  rcases eq_or_ne u 0 with rfl | hn
  · rw [norm_zero, inv_zero, zero_mul, mul_assoc 2]
    exact add_nonneg (mul_nonneg zero_le_two hw) (by positivity)
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hn)]
  refine ((norm_sub_le _ _).trans (add_le_add hd' he)).trans_eq ?_
  unfold W
  ring

/-- A dominated convergence argument with an additional majorant whose
mass tends to zero. The extra term can move with the singularity. -/
private theorem dominated_with_remainder {f r : E → E → ℝ} {g : E → ℝ}
    (hf : ∀ u, Integrable (f u)) (hg : Integrable g) (hr : ∀ u, Integrable (r u))
    (hf₀ : ∀ u z, 0 ≤ f u z) (hg₀ : ∀ z, 0 ≤ g z) (hr₀ : ∀ u z, 0 ≤ r u z)
    (hfg : ∀ u z, f u z ≤ g z + r u z)
    (hlim : ∀ z, Tendsto (fun u => f u z) (𝓝 0) (𝓝 0))
    (hrlim : Tendsto (fun u => ∫ z, r u z) (𝓝 0) (𝓝 0)) :
    Tendsto (fun u => ∫ z, f u z) (𝓝 0) (𝓝 0) := by
  let a (u z : E) := min (f u z) (g z)
  have ham (u : E) : AEStronglyMeasurable (a u) volume :=
    ((hf u).aestronglyMeasurable.aemeasurable.min
      hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hab (u z : E) : ‖a u z‖ ≤ g z := by
    rw [Real.norm_of_nonneg (show 0 ≤ a u z from le_min (hf₀ u z) (hg₀ z))]
    exact min_le_right _ _
  have ha (u : E) : Integrable (a u) := hg.mono' (ham u) (Eventually.of_forall (hab u))
  have hat (z : E) : Tendsto (fun u => a u z) (𝓝 0) (𝓝 0) := by
    simpa only [a, min_eq_left (hg₀ z)] using (hlim z).min
      (tendsto_const_nhds (x := g z))
  have hal := tendsto_integral_filter_of_dominated_convergence (F := a)
    (f := fun _ => (0 : ℝ)) g (Eventually.of_forall ham)
    (Eventually.of_forall fun u => Eventually.of_forall (hab u)) hg (Eventually.of_forall hat)
  rw [integral_zero] at hal
  have hsum := hal.add hrlim
  rw [zero_add] at hsum
  refine squeeze_zero (fun u => integral_nonneg (hf₀ u)) ?_ hsum
  intro u
  rw [← integral_add (ha u) (hr u)]
  apply integral_mono (hf u) ((ha u).add (hr u))
  intro z
  change f u z ≤ min (f u z) (g z) + r u z
  rw [← min_add_add_right]
  exact le_min (le_add_of_nonneg_right (hr₀ u z)) (hfg u z)

private theorem scaledError_integral_tendsto (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) (hL : 0 ≤ L)
    (hl : ∀ y, ‖h y - h x‖ ≤ L * ‖y - x‖) :
    Tendsto (fun u => ∫ z, scaledError α h x u z) (𝓝 0) (𝓝 0) := by
  have hM : 0 ≤ 2 * M := mul_nonneg zero_le_two ((norm_nonneg _).trans (hb 0))
  have hC := incrementFarConstant_pos ha hu
  have hd := centeredDerivative_integrable ha hu hm hb hL hl
  have hi (u : E) : Integrable (scaledError α h x u) :=
    ((shiftedKernel_smul_integrable ha hu hm hb x u).sub
      (hd.apply_continuousLinearMap u)).norm.const_mul _
  refine dominated_with_remainder hi
    ((derivativeWeight_integrable ha hu hM hL).const_mul (2 * incrementFarConstant α))
    (r := fun u z => 2 * L * ‖shiftedKernel α u z‖)
    (fun u => (shiftedKernel_integrable ha hu u).norm.const_mul _)
    (fun u z => by unfold scaledError; positivity)
    (fun z => mul_nonneg (by positivity) (derivativeWeight_nonneg α hM hL z))
    (fun u z => by positivity) (scaledError_le ha hu hb hL hl) (scaledError_tendsto α h x) ?_
  have hpow : Tendsto (fun u : E => ‖u‖ ^ (1 - α)) (𝓝 0) (𝓝 0) := by
    have ht := (continuous_norm.tendsto (0 : E)).rpow_const (p := 1 - α)
      (Or.inr (sub_pos.mpr hu).le)
    rw [norm_zero, Real.zero_rpow (sub_pos.mpr hu).ne'] at ht
    exact ht
  have ht := (hpow.const_mul (incrementConstant α)).const_mul (2 * L)
  rw [mul_zero, mul_zero] at ht
  refine squeeze_zero (fun u => integral_nonneg fun z => by positivity) (fun u => ?_) ht
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shiftedKernel_integral_le ha hu u) (by positivity)

/-- Differentiability only requires control of differences based at `x`.
The density can be merely measurable away from this point. -/
theorem hasFDerivAt_centeredVelocity_pointwise (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) (hL : 0 ≤ L)
    (hl : ∀ y, ‖h y - h x‖ ≤ L * ‖y - x‖) :
    HasFDerivAt (centeredVelocity α h) (centeredDerivative α h x) x := by
  have hd := centeredDerivative_integrable ha hu hm hb hL hl
  have hq (u : E) : ‖u‖⁻¹ * ‖centeredVelocity α h (x + u) - centeredVelocity α h x -
      centeredDerivative α h x u‖ ≤ ∫ z, scaledError α h x u z := by
    rw [centeredVelocity_sub_translate ha hu hm hb x u, centeredDerivative,
      ContinuousLinearMap.integral_apply hd]
    change ‖u‖⁻¹ * ‖(∫ z, (h (x - z) - h x) • shiftedKernel α u z) -
      (∫ z, ((h (x - z) - h x) • fderiv ℝ (kernel α) z) u)‖ ≤ _
    rw [← integral_sub (shiftedKernel_smul_integrable ha hu hm hb x u)
      (hd.apply_continuousLinearMap u)]
    unfold scaledError
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have hlim := squeeze_zero (fun u => by positivity) hq
    (scaledError_integral_tendsto ha hu hm hb hL hl)
  have ht : Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 0) := by
    have hh : Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 (x - x)) :=
      (continuous_id.sub continuous_const : Continuous (fun y : E => y - x)).tendsto x
    rw [sub_self] at hh
    exact hh
  rw [hasFDerivAt_iff_tendsto]
  apply (hlim.comp ht).congr'
  filter_upwards with y
  simp only [Function.comp_apply, show x + (y - x) = y by abel]

theorem hasFDerivAt_centeredVelocity (ha : 0 < α) (hu : α < 1)
    {K : ℝ≥0} (hl : LipschitzWith K h) (hb : ∀ z, ‖h z‖ ≤ M) (x : E) :
    HasFDerivAt (centeredVelocity α h) (centeredDerivative α h x) x :=
  hasFDerivAt_centeredVelocity_pointwise ha hu hl.continuous.measurable hb K.coe_nonneg
    (fun y => hl.norm_sub_le y x)

theorem norm_fderiv_centeredVelocity_le (ha : 0 < α) (hu : α < 1)
    {K : ℝ≥0} (hl : LipschitzWith K h) (hb : ∀ z, ‖h z‖ ≤ M) (x : E) :
    ‖fderiv ℝ (centeredVelocity α h) x‖ ≤
      gradientConstant α * M ^ (1 - α) * (K : ℝ) ^ α := by
  rw [(hasFDerivAt_centeredVelocity ha hu hl hb x).fderiv]
  exact norm_centeredDerivative_le ha hu hl.continuous.measurable hb K.coe_nonneg
    (fun y => hl.norm_sub_le y x)

theorem centeredDerivative_add_const (α : ℝ) (h : E → ℝ) (c : ℝ) (x : E) :
    centeredDerivative α (fun z => h z + c) x = centeredDerivative α h x := by
  simp only [centeredDerivative, add_sub_add_right_eq_sub]

theorem hasFDerivAt_centeredVelocity_schwartz_add_const (ha : 0 < α) (hu : α < 1)
    (f : Data) (c : ℝ) (x : E) :
    HasFDerivAt (centeredVelocity α (fun z => f z + c))
      (centeredDerivative α (fun z => f z + c) x) x := by
  rw [centeredVelocity_add_const ha hu f.continuous.measurable (f.norm_le_seminorm ℝ) c,
    centeredDerivative_add_const]
  exact hasFDerivAt_centeredVelocity_pointwise ha hu f.continuous.measurable
    (f.norm_le_seminorm ℝ) ((norm_nonneg _).trans (f.norm_fderiv_le_seminorm ℝ 0))
    (fun _ => f.norm_sub_le_seminorm_mul_norm ℝ)

theorem hasFDerivAt_velocity (ha : 0 < α) (hu : α < 1) (f : Data) (x : E) :
    HasFDerivAt (velocity α f) (centeredDerivative α f x) x := by
  have hd := hasFDerivAt_centeredVelocity_pointwise ha hu f.continuous.measurable
    (f.norm_le_seminorm ℝ) ((norm_nonneg _).trans (f.norm_fderiv_le_seminorm ℝ 0))
    (x := x) (fun _ => f.norm_sub_le_seminorm_mul_norm ℝ)
  have he : velocity α f = fun y => centeredVelocity α f y + velocity α f 0 := by
    funext y
    rw [centeredVelocity_schwartz ha hu f, sub_add_cancel]
  rw [he]
  exact hd.add_const _

theorem norm_fderiv_velocity_le_interpolation (ha : 0 < α) (hu : α < 1)
    (f : Data) {M L : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) (hL : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (x : E) :
    ‖fderiv ℝ (velocity α f) x‖ ≤ gradientConstant α * M ^ (1 - α) * L ^ α := by
  rw [(hasFDerivAt_velocity ha hu f x).fderiv]
  apply norm_centeredDerivative_le ha hu f.continuous.measurable hb
    ((norm_nonneg _).trans (hL 0))
  intro y
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (f.smooth 1).differentiable (by simp) z)
    (fun z _ => hL z) convex_univ (mem_univ x) (mem_univ y)

theorem norm_fderiv_velocity_le (ha : 0 < α) (hu : α < 1)
    (f : Data) {M L : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) (hL : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (x : E) :
    ‖fderiv ℝ (velocity α f) x‖ ≤ gradientConstant α * (M + L) := by
  have hm := (norm_nonneg _).trans (hb 0)
  have hl := (norm_nonneg _).trans (hL 0)
  have he : (M + L) ^ (1 - α) * (M + L) ^ α = M + L := by
    rcases (add_nonneg hm hl).eq_or_lt with hz | hp
    · rw [← hz, Real.zero_rpow ha.ne', mul_zero]
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  refine (norm_fderiv_velocity_le_interpolation ha hu f hb hL x).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (gradientConstant_nonneg ha hu)
  exact (mul_le_mul (Real.rpow_le_rpow hm (le_add_of_nonneg_right hl) (sub_pos.mpr hu).le)
    (Real.rpow_le_rpow hl (le_add_of_nonneg_left hm) ha.le) (by positivity)
    (by positivity)).trans_eq he

/-- A local Lipschitz bound suffices on any disk centered at the point.
Outside this disk the oscillation is controlled by `2M`. -/
theorem hasFDerivAt_centeredVelocity_local (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) {r : ℝ} (hr : 0 < r)
    (hl : ∀ y ∈ ball x r, ‖h y - h x‖ ≤ L * ‖y - x‖) :
    HasFDerivAt (centeredVelocity α h) (centeredDerivative α h x) x ∧
    ‖fderiv ℝ (centeredVelocity α h) x‖ ≤
      gradientConstant α * M ^ (1 - α) * max L (2 * M / r) ^ α := by
  have hM := (norm_nonneg _).trans (hb 0)
  have hp : 0 ≤ max L (2 * M / r) := le_max_of_le_right (by positivity)
  have hs (y : E) : ‖h y - h x‖ ≤ max L (2 * M / r) * ‖y - x‖ := by
    by_cases hy : y ∈ ball x r
    · exact (hl y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [mem_ball, dist_eq_norm, not_lt] at hy
    have ht : ‖h y - h x‖ ≤ 2 * M := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
    exact ht.trans (((div_le_iff₀ hr).mp (le_max_right L (2 * M / r))).trans
      (mul_le_mul_of_nonneg_left hy hp))
  have hd := hasFDerivAt_centeredVelocity_pointwise ha hu hm hb hp hs
  refine ⟨hd, ?_⟩
  rw [hd.fderiv]
  exact norm_centeredDerivative_le ha hu hm hb hp hs

/-- The derivative is continuous for globally Lipschitz bounded densities. -/
theorem continuous_centeredDerivative (ha : 0 < α) (hu : α < 1)
    {K : ℝ≥0} (hl : LipschitzWith K h) (hb : ∀ z, ‖h z‖ ≤ M) :
    Continuous (centeredDerivative α h) := by
  have hm := hl.continuous.measurable
  have hM : 0 ≤ 2 * M := mul_nonneg zero_le_two ((norm_nonneg _).trans (hb 0))
  let F (y z : E) : E →L[ℝ] E := (h (y - z) - h y) • fderiv ℝ (kernel α) z
  have hi (y : E) : Integrable (F y) :=
    centeredDerivative_integrable ha hu hm hb K.coe_nonneg (fun z => hl.norm_sub_le z y)
  have hc (z : E) : Continuous (fun y => F y z) :=
    ((hl.continuous.comp (continuous_id.sub continuous_const)).sub hl.continuous).smul
      continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  exact tendsto_integral_filter_of_dominated_convergence (F := F) (f := F x)
    (fun z => incrementFarConstant α * derivativeWeight α (2 * M) K z)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall
      (centeredDerivative_majorant ha hu hb (fun z => hl.norm_sub_le z y)))
    ((derivativeWeight_integrable ha hu hM K.coe_nonneg).const_mul _)
    (Eventually.of_forall fun z => (hc z).tendsto x)

theorem contDiff_one_centeredVelocity (ha : 0 < α) (hu : α < 1)
    {K : ℝ≥0} (hl : LipschitzWith K h) (hb : ∀ z, ‖h z‖ ≤ M) :
    ContDiff ℝ 1 (centeredVelocity α h) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨centeredDerivative α h,
    continuous_centeredDerivative ha hu hl hb, hasFDerivAt_centeredVelocity ha hu hl hb⟩

/-- Uniform continuity on the whole plane, with no continuity assumption
on the scalar. -/
theorem uniformContinuous_centeredVelocity (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) :
    UniformContinuous (centeredVelocity α h) := by
  have ht : Tendsto (fun t : ℝ => incrementConstant α * M * t ^ (1 - α)) (𝓝 0) (𝓝 0) := by
    have ht₀ : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    have hp := (ht₀.rpow_const (p := 1 - α)
      (Or.inr (sub_pos.mpr hu).le)).const_mul (incrementConstant α * M)
    rw [Real.zero_rpow (sub_pos.mpr hu).ne', mul_zero] at hp
    exact hp
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  refine (norm_centeredVelocity_sub_le ha hu hm hb x y).trans_lt (hd (y := ‖x - y‖) ?_)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]

end Gsqg.Plane
