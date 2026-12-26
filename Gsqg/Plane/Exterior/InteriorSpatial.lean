module

public import Gsqg.Plane.Exterior.InteriorIntegral
public import Gsqg.Plane.DerivativeWeight

/-!
# The spatial derivatives of an exterior source

The scalar need not be differentiable or integrable. Its vanishing near the
observation ball removes the singularity at the field point. We keep the
kernel difference at order zero, even if the scalar tends to a nonzero
constant at infinity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Exterior.Interior

variable {α : ℝ} {h : E → ℝ} {x : E}

/-- The integrand as a function of the observation point `x`. -/
def integrand (α : ℝ) (h : E → ℝ) (y x : E) : E :=
  h y • kernelIncrement α x 0 y

private theorem off_support {y : E} (hy : ¬ ‖y‖ ≤ 8) (hx : ‖x‖ < 5) :
    x - y ≠ 0 := by
  intro he
  have : x = y := sub_eq_zero.mp he
  rw [this] at hx
  linarith

private theorem increment_smooth (α : ℝ) {y : E} (hy : ¬ ‖y‖ ≤ 8) (hx : ‖x‖ < 5) :
    ContDiffAt ℝ ∞ (fun z => kernelIncrement α z 0 y) x := by
  have hd : ContDiffAt ℝ ∞ (fun z => kernel α (z - y)) x :=
    (kernel_smooth_off_zero α (off_support hy hx)).comp (f := fun z => z - y) x
      (contDiffAt_id.sub contDiffAt_const)
  exact hd.sub contDiffAt_const

theorem integrand_smooth (α : ℝ) (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0)
    (hx : ‖x‖ < 5) (y : E) :
    ContDiffAt ℝ ∞ (integrand α h y) x := by
  unfold integrand
  by_cases hy : ‖y‖ ≤ 8
  · simp only [hz y hy, zero_smul]
    exact contDiffAt_const
  exact (increment_smooth α hy hx).const_smul (h y)

theorem integrand_derivative (α : ℝ) (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0)
    (hx : ‖x‖ < 5) {n : ℕ} (hn : 1 ≤ n) (y : E) :
    iteratedFDeriv ℝ n (integrand α h y) x =
      h y • iteratedFDeriv ℝ n (kernel α) (x-y) := by
  unfold integrand
  by_cases hy : ‖y‖ ≤ 8
  · simp [hz y hy]
  rw [iteratedFDeriv_const_smul_apply' ((increment_smooth α hy hx).of_le (by simp))]
  unfold kernelIncrement
  rw [iteratedFDeriv_sub_const_apply hn, iteratedFDeriv_comp_sub]

theorem derivative_measurable (α : ℝ) (hm : Measurable h)
    (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0)
    (hx : ‖x‖ < 5) {n : ℕ} (hn : 1 ≤ n) :
    AEStronglyMeasurable (fun y => iteratedFDeriv ℝ n (integrand α h y) x) volume := by
  simp_rw [integrand_derivative α hz hx hn]
  have hc : ContinuousOn (fun y => iteratedFDeriv ℝ n (kernel α) (x - y)) {x}ᶜ := by
    intro y hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    exact (((kernel_smooth_off_zero α hne).continuousAt_iteratedFDeriv (by simp)).comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hh := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton x).compl
  rw [restrict_compl_singleton] at hh
  exact hm.aestronglyMeasurable.smul hh

variable {m l A : ℝ}

/-- Separation costs only a fixed factor at all positive orders. -/
theorem exterior_radial_bound (ha : 0 < α)
    {n : ℕ} (hn : 1 ≤ n) {y : E} (hy : ¬ ‖y‖ ≤ 8) (hx : ‖x‖ < 5) :
    ‖x-y‖ ^ (-(1 + α + n)) ≤
      (1 / 3 : ℝ) ^ (-(2 + α)) * ‖y‖ ^ (-(2 + α)) := by
  have hs := norm_sub_norm_le y x
  rw [norm_sub_rev] at hs
  have hr : 0 < ‖y‖ := by linarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 3) hr.le]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ ‖x - y‖)
    (by linarith : -(1 + α + (n : ℝ)) ≤ -(2 + α))).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))

theorem integrand_norm_le (ha : 0 < α) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0)
    {n : ℕ} (hn : 1 ≤ n) (hA : 0 ≤ A)
    (hk : ∀ z : E, z ≠ 0 →
      ‖iteratedFDeriv ℝ n (kernel α) z‖ ≤ A * ‖z‖ ^ (-(1 + α + n)))
    (hx : ‖x‖ < 5) (y : E) :
    ‖iteratedFDeriv ℝ n (integrand α h y) x‖ ≤
      A * (1 / 3 : ℝ) ^ (-(2 + α)) * derivativeWeight α m l y := by
  rw [integrand_derivative α hz hx hn, norm_smul]
  by_cases hy : ‖y‖ ≤ 8
  · rw [hz y hy, norm_zero, zero_mul]
    exact mul_nonneg (by positivity) (derivativeWeight_nonneg _ hm hl _)
  have hk' := (hk (x-y) (off_support hy hx)).trans
    (mul_le_mul_of_nonneg_left (exterior_radial_bound ha hn hy hx) hA)
  exact (mul_le_mul (hb y) hk' (norm_nonneg _) (by positivity)).trans_eq
    (by unfold derivativeWeight; ring)

private theorem integrable_zeroth (ha : 0 < α) (hu : α < 1) (hh : Measurable h)
    (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) (x : E) :
    Integrable (fun y => iteratedFDeriv ℝ 0 (integrand α h y) x) := by
  have hi := smul_kernelIncrement_integrable ha hu hh
    (fun z => (hb z).trans (min_le_left _ _)) x 0
  exact (continuousMultilinearCurryFin0 ℝ E E).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi

/-- Smoothness, derivative identity and quantitative estimates for a
bounded exterior component. Here `C n` is any upper bound for the kernel of
order `n` on the unit sphere with the corresponding homogeneity estimate. -/
theorem spatial_estimates (ha : 0 < α) (hu : α < 1)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hh : Measurable h)
    (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0)
    (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (hk : ∀ (n : ℕ) (z : E), z ≠ 0 →
      ‖iteratedFDeriv ℝ n (kernel α) z‖ ≤ C n * ‖z‖ ^ (-(1 + α + n))) :
    ContDiffOn ℝ ∞ (centeredVelocity α h) (ball (0 : E) 5) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : E, ‖x‖ < 5 →
      iteratedFDeriv ℝ n (centeredVelocity α h) x =
        (∫ y, h y • iteratedFDeriv ℝ n (kernel α) (x-y)) ∧
      ‖iteratedFDeriv ℝ n (centeredVelocity α h) x‖ ≤
        C n * ((1 / 3 : ℝ) ^ (-(2 + α)) * derivativeWeightConstant α) *
          (m ^ (1 - α) * l ^ α) := by
  let w := fun j : ℕ => fun y => C j * (1 / 3 : ℝ) ^ (-(2 + α)) * derivativeWeight α m l y
  have hw (j : ℕ) : Integrable (w j) :=
    (derivativeWeight_integrable ha hu hm hl).const_mul _
  have hwb (j : ℕ) (hj : 1 ≤ j) (z : E) (hz' : ‖z‖ < 5) (y : E) :
      ‖iteratedFDeriv ℝ j (integrand α h y) z‖ ≤ w j y :=
    integrand_norm_le ha hm hl hb hz hj (hC j) (hk j) hz' y
  have hi (j : ℕ) (z : E) (hz' : z ∈ ball (0 : E) 5) :
      Integrable (fun y => iteratedFDeriv ℝ j (integrand α h y) z) := by
    rw [mem_ball_zero_iff] at hz'
    cases j with
    | zero => exact integrable_zeroth ha hu hh hb z
    | succ i =>
      exact (hw (i+1)).mono' (derivative_measurable α hh hz hz' (Nat.succ_pos i))
        (Eventually.of_forall (hwb (i+1) (Nat.succ_pos i) z hz'))
  have hs (z : E) (hz' : z ∈ ball (0 : E) 5) (y : E) :
      ContDiffAt ℝ ∞ (integrand α h y) z :=
    integrand_smooth α hz (mem_ball_zero_iff.mp hz') y
  have hdom (i : ℕ) : ∃ W : E → ℝ, Integrable W ∧ ∀ z ∈ ball (0 : E) 5,
      ∀ y, ‖iteratedFDeriv ℝ (i+1) (integrand α h y) z‖ ≤ W y :=
    ⟨w (i+1), hw (i+1), fun z hz' => hwb (i+1) (Nat.succ_pos i) z (mem_ball_zero_iff.mp hz')⟩
  refine ⟨contDiffOn_integral_on_open isOpen_ball (integrand α h) hs hi hdom, ?_⟩
  intro n hn x hx
  have hd : iteratedFDeriv ℝ n (centeredVelocity α h) x =
      ∫ y, iteratedFDeriv ℝ n (integrand α h y) x :=
    iteratedFDeriv_integral_on_open isOpen_ball (integrand α h) hs hi hdom n x
      (mem_ball_zero_iff.mpr hx)
  rw [hd]
  constructor
  · simp_rw [integrand_derivative α hz hx hn]
  · refine (norm_integral_le_of_norm_le (hw n)
      (Eventually.of_forall (hwb n hn x hx))).trans ?_
    unfold w
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_derivativeWeight_le ha hu hm hl)
      (mul_nonneg (hC n) (by positivity))).trans_eq (by ring)

end Gsqg.Plane.Exterior.Interior
