module

public import Gsqg.Plane.Exterior.Time
public import Gsqg.Plane.Exterior.Interior

/-!
# Continuity and time variation of the exterior velocity gradient at the center

The spatial separation supplies an integrable majorant uniform in
the trial parameter. Time variation uses the relative transport estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric

namespace Gsqg.Plane.Exterior

variable {α : ℝ}

private theorem continuous_integral_grad (ha : 0 < α) (hu : α < 1)
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → E → ℝ} {M : ℝ}
    (hc : ∀ y, Continuous fun x => g x y) (hm : ∀ x, Measurable (g x))
    (hM : ∀ x y, ‖g x y‖ ≤ M) (hz : ∀ x y, ‖y‖ ≤ 8 → g x y = 0) :
    Continuous fun x => ∫ y : E, g x y • fderiv ℝ (kernel α) (-y) := by
  let B := kernelDerivativeConstant α
  let c := |M| * B ^ 2
  have hn : 0 ≤ c := by unfold c; positivity
  have hb (x : X) (y : E) :
      ‖g x y • fderiv ℝ (kernel α) (-y)‖ ≤ c * kernelTail α 1 y := by
    rcases le_or_gt ‖y‖ 8 with hy | hy
    · rw [norm_smul, hz x y hy, norm_zero, zero_mul]
      exact mul_nonneg hn (kernelTail_nonneg _ _ _)
    have hy' : 1 < ‖y‖ := by linarith
    have hy0 := norm_pos_iff.mp (zero_lt_one.trans hy')
    have hj : ‖fderiv ℝ (kernel α) (-y)‖ ≤ B ^ 2 * ‖y‖ ^ (-(2 + α)) := by
      have h := norm_iteratedFDeriv_kernel_le ha hu 1 (neg_ne_zero.mpr hy0)
      rw [norm_iteratedFDeriv_one, Nat.cast_one, norm_neg, show 1 + α + 1 = 2 + α by ring] at h
      simpa [B] using h
    rw [norm_smul, kernelTail, indicator_of_mem (mem_Ioi.mpr hy'), show c = |M| * B ^ 2 from rfl,
      mul_assoc]
    exact mul_le_mul ((hM x y).trans (le_abs_self M)) hj (norm_nonneg _) (abs_nonneg _)
  refine continuous_of_dominated (F := fun x y => g x y • fderiv ℝ (kernel α) (-y))
    (fun x => ?_) (fun x => Eventually.of_forall (hb x))
    ((kernelTail_integrable ha zero_lt_one).const_mul c) (Eventually.of_forall fun y => ?_)
  · exact ((hm x).smul ((measurable_fderiv ℝ (kernel α)).comp measurable_neg)).aestronglyMeasurable
  · exact (hc y).smul continuous_const

/-- The observed gradient is continuous in the trial parameter when the
exterior components have a common amplitude bound and a common plateau. -/
theorem continuous_exterior_deriv (ha : 0 < α) (hu : α < 1)
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → E → ℝ} {M : ℝ}
    (hc : ∀ y, Continuous fun x => g x y) (hm : ∀ x, Measurable (g x))
    (hM : ∀ x y, ‖g x y‖ ≤ M) (hz : ∀ x y, ‖y‖ ≤ 8 → g x y = 0) :
    Continuous fun x => fderiv ℝ (centeredVelocity α (g x)) 0 := by
  let m := |M| + 1
  have hp : 0 < m := by unfold m; positivity
  have hb (x : X) (y : E) : ‖g x y‖ ≤ min m (m * ‖y‖) := by
    rcases le_or_gt ‖y‖ 8 with hy | hy
    · rw [hz x y hy, norm_zero]
      positivity
    have h : ‖g x y‖ ≤ m :=
      (hM x y).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    exact le_min h (h.trans (le_mul_of_one_le_right hp.le (by linarith)))
  have he : (fun x => fderiv ℝ (centeredVelocity α (g x)) 0) =
      (fun x => ∫ y : E, g x y • fderiv ℝ (kernel α) (-y)) :=
    funext fun x => interior_fderiv_zero ha hu hp hp (hm x) (hb x) (hz x)
  rw [he]
  exact continuous_integral_grad ha hu hc hm hM hz

/-- Transport by the relative map `U` gives the same variation estimate
for the actual center derivative as for its integral representation. -/
theorem exists_time_slope_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m l δ : ℝ}, 0 < m → 0 < l → 0 ≤ δ → δ ≤ 1 / 2 →
      ∀ {g h : E → ℝ}, Measurable g → Measurable h →
      (∀ y, ‖g y‖ ≤ min m (l * ‖y‖)) → (∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) →
      (∀ y, ‖y‖ ≤ 8 → g y = 0) → (∀ y, ‖y‖ ≤ 8 → h y = 0) →
      ∀ {U : E → E}, MeasurePreserving U → (∀ y, h (U y) = g y) →
      (∀ y, g y ≠ 0 → ‖U y - y‖ ≤ δ * ‖y‖) →
      ‖fderiv ℝ (centeredVelocity α h) 0 - fderiv ℝ (centeredVelocity α g) 0‖ ≤
        C * δ * (m ^ (1 - α) * l ^ α) := by
  obtain ⟨C, hC, he⟩ := exists_time_bound ha hu
  refine ⟨C, hC, ?_⟩
  intro m l δ hm hl hd hd' g h mg mh bg bh zg zh U hp hg hU
  rw [interior_fderiv_zero ha hu hm hl mg bg zg,
    interior_fderiv_zero ha hu hm hl mh bh zh]
  exact he hm hl hd hd' mg mh bg bh hp hg hU

end Gsqg.Plane.Exterior
