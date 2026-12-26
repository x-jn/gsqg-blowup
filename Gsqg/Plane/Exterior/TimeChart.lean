module

public import Gsqg.Plane.Exterior.Coordinates
public import Gsqg.Plane.Exterior.TimeSlope

/-!
# The observed exterior derivative in the flow coordinates
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Gsqg.Plane.Exterior

variable {α : ℝ}

/-- Conjugating the actual derivative by the coordinate map gives the
derivative of the centered velocity in product coordinates. -/
theorem inc_hasFDerivAt_zero (ha : 0 < α) (hu : α < 1)
    {m l : ℝ} (hm : 0 < m) (hl : 0 < l) {h : E → ℝ}
    (hh : Measurable h) (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖))
    (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0) :
    HasFDerivAt (inc α h) (inChartD (fderiv ℝ (centeredVelocity α h) 0)) 0 := by
  refine inChart_deriv (v := centeredVelocity α h) (z := 0) ?_
  rw [map_zero]
  exact ((interior_smooth ha hu hm hl hh hb hz (x := 0) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt

theorem inc_diff_zero (ha : 0 < α) (hu : α < 1)
    {m l : ℝ} (hm : 0 < m) (hl : 0 < l) {h : E → ℝ}
    (hh : Measurable h) (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖))
    (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0) :
    DifferentiableAt ℝ (inc α h) 0 :=
  (inc_hasFDerivAt_zero ha hu hm hl hh hb hz).differentiableAt

/-- Continuity of the matrix observed in product coordinates. -/
theorem continuous_inc_deriv (ha : 0 < α) (hu : α < 1)
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → E → ℝ} {M : ℝ}
    (hc : ∀ y, Continuous fun x => g x y) (hm : ∀ x, Measurable (g x))
    (hM : ∀ x y, ‖g x y‖ ≤ M) (hz : ∀ x y, ‖y‖ ≤ 8 → g x y = 0) :
    Continuous fun x => fderiv ℝ (inc α (g x)) 0 := by
  let m := |M| + 1
  have hp : 0 < m := by unfold m; positivity
  have hb (x : X) (y : E) : ‖g x y‖ ≤ min m (m * ‖y‖) := by
    rcases le_or_gt ‖y‖ 8 with hy | hy
    · rw [hz x y hy, norm_zero]
      positivity
    have h : ‖g x y‖ ≤ m :=
      (hM x y).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    exact le_min h (h.trans (le_mul_of_one_le_right hp.le (by linarith)))
  have he : (fun x => fderiv ℝ (inc α (g x)) 0) =
      inChartD ∘ (fun x => fderiv ℝ (centeredVelocity α (g x)) 0) :=
    funext fun x => (inc_hasFDerivAt_zero ha hu hp hp (hm x) (hb x) (hz x)).fderiv
  rw [he]
  exact continuous_inChartD.comp (continuous_exterior_deriv ha hu hc hm hM hz)

/-- A relative displacement bound in Euclidean coordinates controls the
change of the observed matrix in the maximum norm. -/
theorem exists_chart_slope_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m l δ : ℝ}, 0 < m → 0 < l → 0 ≤ δ → δ ≤ 1 / 2 →
      ∀ {g h : E → ℝ}, Measurable g → Measurable h →
      (∀ y, ‖g y‖ ≤ min m (l * ‖y‖)) → (∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) →
      (∀ y, ‖y‖ ≤ 8 → g y = 0) → (∀ y, ‖y‖ ≤ 8 → h y = 0) →
      ∀ {U : E → E}, MeasurePreserving U → (∀ y, h (U y) = g y) →
      (∀ y, g y ≠ 0 → ‖U y - y‖ ≤ δ * ‖y‖) →
      ‖fderiv ℝ (inc α h) 0 - fderiv ℝ (inc α g) 0‖ ≤
        C * δ * (m ^ (1 - α) * l ^ α) := by
  obtain ⟨C, hC, he⟩ := exists_time_slope_bound ha hu
  refine ⟨2 * C, by linarith, ?_⟩
  intro m l δ hm hl hd hd' g h mg mh bg bh zg zh U hp hg hU
  rw [(inc_hasFDerivAt_zero ha hu hm hl mh bh zh).fderiv,
    (inc_hasFDerivAt_zero ha hu hm hl mg bg zg).fderiv, inChartD_sub]
  exact (inChartD_bound _).trans ((mul_le_mul_of_nonneg_left
    (he hm hl hd hd' mg mh bg bh zg zh hp hg hU) zero_le_two).trans_eq (by ring))

end Gsqg.Plane.Exterior
