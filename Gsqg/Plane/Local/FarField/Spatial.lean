module

public import Gsqg.Plane.Local
public import Gsqg.Plane.KernelDerivative
public import Gsqg.Plane.Exterior.InteriorIntegral

/-!
# Spatial derivatives away from the source

On the ball of half the separation radius every nonzero source value
sees the smooth part of the kernel. The mass of the source gives a common
integrable majorant at each order. After differentiating we use the full
separation radius at the observation point.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {α r : ℝ}

/-- The explicit order-`n` kernel bound at separation radius `r`. -/
def farKernelBound (α r : ℝ) (n : ℕ) : ℝ :=
  kernelDerivativeConstant α ^ (n + 1) * n.factorial * r ^ (-(1 + α + n))

theorem farKernelBound_nonneg (α : ℝ) (hr : 0 < r) (n : ℕ) :
    0 ≤ farKernelBound α r n := by
  have := kernelDerivativeConstant_pos α
  unfold farKernelBound
  positivity

theorem far_kernel_bound (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    {z : E} (hz : r ≤ ‖z‖) :
    ‖iteratedFDeriv ℝ n (kernel α) z‖ ≤ farKernelBound α r n := by
  have hc := kernelDerivativeConstant_pos α
  refine (norm_iteratedFDeriv_kernel_le ha hb n (norm_pos_iff.mp (hr.trans_le hz))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hz (neg_nonpos.mpr (by positivity)))
    (by positivity)

private theorem far_majorant (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    (f : Data) (x : E) (hz : ∀ y, ‖x-y‖ < r → f y = 0) (y : E) :
    ‖f y • iteratedFDeriv ℝ n (kernel α) (x-y)‖ ≤ farKernelBound α r n * ‖f y‖ := by
  rw [norm_smul, mul_comm]
  by_cases hy : r ≤ ‖x-y‖
  · exact mul_le_mul_of_nonneg_right (far_kernel_bound ha hb hr n hy) (norm_nonneg _)
  rw [hz y (lt_of_not_ge hy), norm_zero, mul_zero, mul_zero]

/-- Absolute convergence of the integral after moving every derivative
onto the kernel. -/
theorem far_velocity_integrable (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    (f : Data) (x : E) (hz : ∀ y, ‖x-y‖ < r → f y = 0) :
    Integrable (fun y => f y • iteratedFDeriv ℝ n (kernel α) (x-y)) := by
  have hc : ContinuousOn (fun y => iteratedFDeriv ℝ n (kernel α) (x-y)) {x}ᶜ := by
    intro y hy
    have hne : x-y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    exact (((kernel_smooth_off_zero α hne).continuousAt_iteratedFDeriv (by simp)).comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hm := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton x).compl
  rw [restrict_compl_singleton] at hm
  exact (f.integrable.norm.const_mul (farKernelBound α r n)).mono'
    (f.continuous.aestronglyMeasurable.smul hm)
    (Eventually.of_forall (far_majorant ha hb hr n f x hz))

private theorem far_integrand (α : ℝ) (hr : 0 < r) (f : Data) (x : E)
    (hz : ∀ y, ‖x-y‖ < r → f y = 0) (y : E) :
    ContDiffAt ℝ ∞ (fun z => f y • kernel α (z-y)) x ∧
    ∀ n : ℕ, iteratedFDeriv ℝ n (fun z => f y • kernel α (z-y)) x =
      f y • iteratedFDeriv ℝ n (kernel α) (x-y) := by
  by_cases hy : f y = 0
  · simp only [hy, zero_smul]
    exact ⟨contDiffAt_const, fun n => by simp⟩
  have hne : x-y ≠ 0 := norm_pos_iff.mp (hr.trans_le (le_of_not_gt (mt (hz y) hy)))
  have hs : ContDiffAt ℝ ∞ (fun z => kernel α (z-y)) x :=
    (kernel_smooth_off_zero α hne).comp (f := fun z => z-y) x
      (contDiffAt_id.sub contDiffAt_const)
  refine ⟨hs.const_smul _, fun n => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)), iteratedFDeriv_comp_sub]

/-- The full multilinear derivative is the integral of the translated
kernel derivative, including order zero. -/
theorem far_velocity_integral (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    (f : Data) (x : E) (hz : ∀ y, ‖x-y‖ < r → f y = 0) :
    iteratedFDeriv ℝ n (velocity α f) x =
      ∫ y, f y • iteratedFDeriv ℝ n (kernel α) (x-y) := by
  let U := ball x (r/2)
  let F := fun y z => f y • kernel α (z-y)
  have hr' := half_pos hr
  have hnear (z : E) (h : z ∈ U) (y : E) (hy : ‖z-y‖ < r/2) : f y = 0 := by
    apply hz
    have hx : ‖x-z‖ < r/2 := by rw [norm_sub_rev, ← dist_eq_norm]; exact h
    linarith [norm_sub_le_norm_sub_add_norm_sub x z y]
  have hs (z : E) (h : z ∈ U) (y : E) : ContDiffAt ℝ ∞ (F y) z :=
    (far_integrand α hr' f z (hnear z h) y).1
  have he (i : ℕ) (z : E) (h : z ∈ U) (y : E) :
      iteratedFDeriv ℝ i (F y) z = f y • iteratedFDeriv ℝ i (kernel α) (z-y) :=
    (far_integrand α hr' f z (hnear z h) y).2 i
  have hi (i : ℕ) (z : E) (h : z ∈ U) :
      Integrable (fun y => iteratedFDeriv ℝ i (F y) z) := by
    simp_rw [he i z h]
    exact far_velocity_integrable ha hb hr' i f z (hnear z h)
  have hw (i : ℕ) : ∃ w : E → ℝ, Integrable w ∧
      ∀ z ∈ U, ∀ y, ‖iteratedFDeriv ℝ (i+1) (F y) z‖ ≤ w y := by
    refine ⟨_, f.integrable.norm.const_mul (farKernelBound α (r/2) (i+1)), ?_⟩
    intro z h y
    rw [he _ z h y]
    exact far_majorant ha hb hr' _ f z (hnear z h) y
  have hx : x ∈ U := mem_ball_self hr'
  exact (Exterior.iteratedFDeriv_integral_on_open isOpen_ball F hs hi hw n x hx).trans
    (integral_congr_ae (Eventually.of_forall (he n x hx)))

theorem far_velocity_le (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    (f : Data) (x : E) (hz : ∀ y, ‖x-y‖ < r → f y = 0) :
    ‖iteratedFDeriv ℝ n (velocity α f) x‖ ≤ farKernelBound α r n * ∫ y, ‖f y‖ := by
  rw [far_velocity_integral ha hb hr n f x hz]
  refine (norm_integral_le_of_norm_le (f.integrable.norm.const_mul (farKernelBound α r n))
    (Eventually.of_forall (far_majorant ha hb hr n f x hz))).trans_eq ?_
  exact integral_const_mul _ _

theorem far_velocity_bound (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Data) (x : E), (∀ y, ‖x-y‖ < r → f y = 0) →
      ‖iteratedFDeriv ℝ n (velocity α f) x‖ ≤ C * ∫ y, ‖f y‖ :=
  ⟨_, farKernelBound_nonneg α hr n, far_velocity_le ha hb hr n⟩

end Gsqg.Plane.Local
