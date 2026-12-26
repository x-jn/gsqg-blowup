module

public import Gsqg.Plane.Core.General.Zoom.Basic
public import Gsqg.Plane.Core.Tail
public import Gsqg.Plane.Seed.MotionTransport

/-!
# A uniform bound for the speed of the transported tail

The tail is bounded by one on an initial compact set of fixed area in
normalized coordinates. Area conservation controls the far integral
at both evaluation points of the increment.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

namespace Gsqg.Plane.Core.General

/-- Both the evaluation at the particle and the evaluation at the
material center contribute to the estimate. -/
def tailCost (α : ℝ) : ℝ := 2 * Core.tailCost α

theorem exists_scale (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ * tailCost α ≤ ε := by
  let d := max 1 (tailCost α)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  let s := min 1 (ε / d)
  have hs : 0 < s := lt_min zero_lt_one (div_pos hε hd)
  exact ⟨s,hs,min_le_left _ _,(mul_le_mul_of_nonneg_left (le_max_right 1 _) hs.le).trans
    ((le_div_iff₀ hd).mp (min_le_right _ _))⟩

variable {α T t : ℝ} {v Φ Ψ : Velocity} {q : Field}

private theorem mass_bound (h : Continuous q) (hc : HasCompactSupport q)
    (hr : ∀ z, q z ∈ Icc (0 : ℝ) 1) (hs : ∀ z, q z ≠ 0 → ‖z‖ ≤ Real.pi / 2) :
    (∫ z : Point, ‖q z‖) ≤ volume.real (closedBall (0 : Point) (Real.pi / 2)) := by
  let B := closedBall (0 : Point) (Real.pi / 2)
  have hi : Integrable (B.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb (z : Point) : ‖q z‖ ≤ B.indicator (fun _ => (1 : ℝ)) z := by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, Real.norm_of_nonneg (hr z).1]
      exact (hr z).2
    · have he : q z = 0 := by
        by_contra he
        exact hz (mem_closedBall_zero_iff.mpr (hs z he))
      rw [he,norm_zero,indicator_of_notMem hz]
  exact (integral_mono (h.integrable_of_hasCompactSupport hc).norm hi hb).trans_eq
    (integral_indicator_one measurableSet_closedBall)

theorem relative_speed (ha : 0 < α) (hb : α < 1)
    (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q)
    (hr : ∀ z, q z ∈ Icc (0 : ℝ) 1) (hs : ∀ z, q z ≠ 0 → ‖z‖ ≤ Real.pi / 2)
    (hf : Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (z : Point) :
    ‖relativeK α (q ∘ Ψ t) z‖ ≤ tailCost α := by
  obtain ⟨hu,hc⟩ := hf.transported ht hq hk
  let f : Data := (hc.comp_homeomorph Local.L.symm.toHomeomorph).toSchwartzMap
    (hu.comp Local.L.symm.contDiff)
  have he (y : E) : f y = q (Ψ t (Local.L.symm y)) := rfl
  have hp : Local.pull f = q ∘ Ψ t := by
    funext y
    rw [Local.pull,he,Local.L.symm_apply_apply]
    rfl
  have hm (y : E) : ‖f y‖ ≤ 1 := by
    rw [he,Real.norm_of_nonneg (hr _).1]
    exact (hr _).2
  have hi : (∫ y : E, ‖f y‖) ≤ volume.real (closedBall (0 : Point) (Real.pi / 2)) :=
    (hf.mass ht q).trans_le (mass_bound hq.continuous hk hr hs)
  have hK (y : Point) : ‖Local.K α (q ∘ Ψ t) y‖ ≤ Core.tailCost α := by
    rw [← hp,Local.K_pull]
    refine (Local.L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_velocity_le ha hb f hm _).trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (add_le_add_right hi _) (velocityConstant_pos ha hb).le
  rw [relativeK, tailCost, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hK z) (hK 0))

end Gsqg.Plane.Core.General
