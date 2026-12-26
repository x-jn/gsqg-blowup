module

public import Gsqg.Plane.Exterior.InteriorSpatial
public import Gsqg.Plane.KernelDerivative

/-!
# Interior estimates for exterior increments on the plane

The constants are independent of the scalar and of its amplitude and
gradient bounds. No symmetry or global integrability assumption is made.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Exterior

variable {α m l : ℝ} {h : E → ℝ}

private theorem interior_estimates (ha : 0 < α) (hu : α < 1) (hm : 0 < m) (hl : 0 < l)
    (hh : Measurable h) (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0) :
    ContDiffOn ℝ ∞ (centeredVelocity α h) (ball (0 : E) 5) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : E, ‖x‖ < 5 →
      iteratedFDeriv ℝ n (centeredVelocity α h) x =
        (∫ y, h y • iteratedFDeriv ℝ n (kernel α) (x-y)) ∧
      ‖iteratedFDeriv ℝ n (centeredVelocity α h) x‖ ≤
        kernelDerivativeConstant α ^ (n+1) * n.factorial *
          ((1 / 3 : ℝ) ^ (-(2 + α)) * derivativeWeightConstant α) *
          (m ^ (1 - α) * l ^ α) := by
  have hc := kernelDerivativeConstant_pos α
  exact Interior.spatial_estimates ha hu hm.le hl.le hh hb hz
    (fun n => kernelDerivativeConstant α ^ (n+1) * n.factorial)
    (fun _ => by positivity) (fun n _ => norm_iteratedFDeriv_kernel_le ha hu n)

/-- The exterior velocity is smooth on a neighborhood of every point in
the closed observation ball. -/
theorem interior_smooth (ha : 0 < α) (hu : α < 1) (hm : 0 < m) (hl : 0 < l)
    (hh : Measurable h) (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0)
    {x : E} (hx : ‖x‖ ≤ 4) : ContDiffAt ℝ ∞ (centeredVelocity α h) x :=
  (interior_estimates ha hu hm hl hh hb hz).1.contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))

/-- The observed velocity gradient at the origin has an ordinary
absolutely convergent integral after subtracting the plateau. -/
theorem interior_fderiv_zero (ha : 0 < α) (hu : α < 1) (hm : 0 < m) (hl : 0 < l)
    (hh : Measurable h) (hb : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) (hz : ∀ y, ‖y‖ ≤ 8 → h y = 0) :
    fderiv ℝ (centeredVelocity α h) 0 = ∫ y : E, h y • fderiv ℝ (kernel α) (-y) := by
  let e := (continuousMultilinearCurryFin1 ℝ E E).toContinuousLinearEquiv
  have he (f : E → E) (x : E) :
      e (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
    ext v : 1
    change continuousMultilinearCurryFin1 ℝ E E _ v = _
    simp
  have hd := ((interior_estimates ha hu hm hl hh hb hz).2 1 le_rfl 0 (by norm_num)).1
  rw [← he, hd, ← e.integral_comp_comm]
  simp_rw [map_smul, he, zero_sub]

/-- A single analytic bound for all positive orders of all admissible
exterior increments. -/
theorem exists_interior_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m l : ℝ}, 0 < m → 0 < l →
      ∀ {h : E → ℝ}, Measurable h →
      (∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) → (∀ y, ‖y‖ ≤ 8 → h y = 0) →
      ∀ n : ℕ, 1 ≤ n → ∀ x : E, ‖x‖ ≤ 4 →
        ‖iteratedFDeriv ℝ n (centeredVelocity α h) x‖ ≤
          C ^ (n+1) * n.factorial * (m ^ (1 - α) * l ^ α) := by
  let D := (1 / 3 : ℝ) ^ (-(2 + α)) * derivativeWeightConstant α
  let B := max 1 D
  have hB : 1 ≤ B := le_max_left _ _
  have hk := kernelDerivativeConstant_pos α
  refine ⟨max 1 (kernelDerivativeConstant α * B), le_max_left _ _, ?_⟩
  intro m l hm hl h hh hb hz n hn x hx
  refine (((interior_estimates ha hu hm hl hh hb hz).2 n hn x (by linarith)).2).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hd : D ≤ B ^ (n+1) := (le_max_right _ _).trans (le_self_pow₀ hB (Nat.succ_ne_zero n))
  refine (mul_le_mul_of_nonneg_left hd (pow_nonneg hk.le _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hk.le (zero_le_one.trans hB)) (le_max_right _ _) _

end Gsqg.Plane.Exterior
