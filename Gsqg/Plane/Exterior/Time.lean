module

public import Gsqg.Plane.Exterior.TimeMeasure
public import Gsqg.Plane.DerivativeWeight
public import Gsqg.Plane.KernelDerivative
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Variation of an exterior velocity gradient under transport

In the material frame the scalar is fixed. A relative bound on the
displacement on its support lets us differentiate the kernel once
more while retaining the integrable majorant for a single derivative.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Exterior

variable {α C δ : ℝ}

/-- A relative displacement inside the half-radius ball gives a gain of one
power of the radius in the mean value estimate for the differentiated kernel. -/
private theorem kernel_grad_relative (ha : 0 < α) (hC : 0 < C)
    (hk : ∀ z : E, z ≠ 0 →
      ‖iteratedFDeriv ℝ 2 (kernel α) z‖ ≤ C * ‖z‖ ^ (-(3 + α)))
    {x y : E} (hy : y ≠ 0) (hd : δ ≤ 1 / 2) (hx : ‖x - y‖ ≤ δ * ‖y‖) :
    ‖fderiv ℝ (kernel α) x - fderiv ℝ (kernel α) y‖ ≤
      C * (1 / 2 : ℝ) ^ (-(3 + α)) * δ * ‖y‖ ^ (-(2 + α)) := by
  let r := 1 / 2 * ‖y‖
  have hy' := norm_pos_iff.mpr hy
  have hr : 0 < r := by unfold r; positivity
  have hxy : x ∈ closedBall y r := by
    rw [mem_closedBall, dist_eq_norm]
    exact hx.trans (mul_le_mul_of_nonneg_right hd hy'.le)
  have hball (z : E) (hz : z ∈ closedBall y r) : r ≤ ‖z‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hj := norm_sub_norm_le y z
    rw [norm_sub_rev] at hj
    unfold r at hz ⊢
    linarith
  have hn (z : E) (hz : z ∈ closedBall y r) : z ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hball z hz))
  have hdif (z : E) (hz : z ∈ closedBall y r) :
      DifferentiableAt ℝ (fderiv ℝ (kernel α)) z :=
    ((kernel_smooth_off_zero α (hn z hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hb (z : E) (hz : z ∈ closedBall y r) :
      ‖fderiv ℝ (fderiv ℝ (kernel α)) z‖ ≤ C * r ^ (-(3 + α)) := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hk z (hn z hz)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr (hball z hz) (by linarith)) hC.le)
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le hdif hb (convex_closedBall y r)
    (mem_closedBall_self hr.le) hxy
  refine he.trans ((mul_le_mul_of_nonneg_left hx (by positivity :
    0 ≤ C * r ^ (-(3 + α)))).trans_eq ?_)
  unfold r
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hy'.le,
    show -(2 + α) = -(3 + α) + 1 by ring, Real.rpow_add_one hy'.ne']
  ring

variable {m l : ℝ}

private theorem integrable_center_grad (ha : 0 < α) (hu : α < 1)
    (hm : 0 < m) (hl : 0 < l)
    (hk : ∀ z : E, z ≠ 0 → ‖fderiv ℝ (kernel α) z‖ ≤ C * ‖z‖ ^ (-(2 + α)))
    {g : E → ℝ} (mg : Measurable g) (bg : ∀ y, ‖g y‖ ≤ min m (l * ‖y‖)) :
    Integrable (fun y : E => g y • fderiv ℝ (kernel α) (-y)) := by
  have hi := (derivativeWeight_integrable ha hu hm.le hl.le).const_mul C
  refine hi.mono' (mg.smul ((measurable_fderiv ℝ (kernel α)).comp
    measurable_neg)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_smul, derivativeWeight, mul_left_comm]
  rcases eq_or_ne y 0 with rfl | hn
  · have hg : ‖g 0‖ = 0 := le_antisymm ((bg 0).trans (by simp [hm.le])) (norm_nonneg _)
    rw [hg, norm_zero, mul_zero, min_eq_right hm.le, zero_mul, zero_mul]
  have hb := hk (-y) (neg_ne_zero.mpr hn)
  rw [norm_neg] at hb
  exact mul_le_mul (bg y) hb (norm_nonneg _) (by positivity)

/-- Push the later field back by the relative flow. Only points carrying
a nonzero exterior scalar need a displacement estimate. -/
private theorem time_estimate (ha : 0 < α) (hu : α < 1)
    {B : ℝ} (hC : 0 < C)
    (hb : ∀ z : E, z ≠ 0 → ‖fderiv ℝ (kernel α) z‖ ≤ B * ‖z‖ ^ (-(2 + α)))
    (hk : ∀ z : E, z ≠ 0 →
      ‖iteratedFDeriv ℝ 2 (kernel α) z‖ ≤ C * ‖z‖ ^ (-(3 + α)))
    (hm : 0 < m) (hl : 0 < l) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 2)
    {g h : E → ℝ} (mg : Measurable g) (mh : Measurable h)
    (bg : ∀ y, ‖g y‖ ≤ min m (l * ‖y‖))
    (bh : ∀ y, ‖h y‖ ≤ min m (l * ‖y‖))
    {U : E → E} (hp : MeasurePreserving U)
    (hg : ∀ y, h (U y) = g y)
    (hU : ∀ y, g y ≠ 0 → ‖U y - y‖ ≤ δ * ‖y‖) :
    ‖(∫ y : E, h y • fderiv ℝ (kernel α) (-y)) -
      (∫ y : E, g y • fderiv ℝ (kernel α) (-y))‖ ≤
    C * (1 / 2 : ℝ) ^ (-(3 + α)) * derivativeWeightConstant α * δ *
      (m ^ (1 - α) * l ^ α) := by
  let H := fun y : E => h y • fderiv ℝ (kernel α) (-y)
  let G := fun y : E => g y • fderiv ℝ (kernel α) (-y)
  let D := C * (1 / 2 : ℝ) ^ (-(3 + α))
  have hD : 0 < D := by unfold D; positivity
  have hi : Integrable H := integrable_center_grad ha hu hm hl hb mh bh
  have gi : Integrable G := integrable_center_grad ha hu hm hl hb mg bg
  have he : (∫ y, H y) = ∫ y, (H ∘ U) y := by
    calc
      _ = ∫ y, H y ∂(Measure.map U volume) := by rw [hp.map_eq]
      _ = _ := integral_map hp.measurable.aemeasurable (by
        rw [hp.map_eq]
        exact hi.aestronglyMeasurable)
  have had (y : E) : ‖(H ∘ U) y - G y‖ ≤ D * δ * derivativeWeight α m l y := by
    simp only [H, G, Function.comp_apply, hg]
    have heq : ‖g y • fderiv ℝ (kernel α) (-U y) - g y • fderiv ℝ (kernel α) (-y)‖ =
        ‖g y‖ * ‖fderiv ℝ (kernel α) (-U y) - fderiv ℝ (kernel α) (-y)‖ :=
      (congrArg norm (smul_sub (g y) (fderiv ℝ (kernel α) (-U y))
        (fderiv ℝ (kernel α) (-y))).symm).trans (norm_smul _ _)
    rw [heq]
    rcases eq_or_ne (g y) 0 with hz | hz
    · rw [hz, norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hD.le hd) (derivativeWeight_nonneg α hm.le hl.le y)
    have hy : y ≠ 0 := by
      intro hy
      subst y
      have hj := (bg 0).trans (min_le_right _ _)
      rw [norm_zero, mul_zero] at hj
      exact hz (norm_eq_zero.mp (le_antisymm hj (norm_nonneg _)))
    have hmvt := kernel_grad_relative ha hC hk (x := -U y) (neg_ne_zero.mpr hy) hd'
      (by rw [neg_sub_neg, norm_sub_rev, norm_neg]; exact hU y hz)
    rw [norm_neg] at hmvt
    refine (mul_le_mul (bg y) hmvt (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold derivativeWeight D
    ring
  change ‖(∫ y, H y) - (∫ y, G y)‖ ≤ D * derivativeWeightConstant α * δ * _
  rw [he, ← integral_sub (hp.integrable_comp_of_integrable hi) gi]
  refine (norm_integral_le_of_norm_le
    ((derivativeWeight_integrable ha hu hm.le hl.le).const_mul (D * δ))
    (Eventually.of_forall had)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_derivativeWeight_le ha hu hm.le hl.le)
    (mul_nonneg hD.le hd)).trans_eq ?_
  ring

/-- The same constant works at every pair of times. The map `U` carries
positions at the first time to positions at the second time. -/
theorem exists_time_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m l δ : ℝ}, 0 < m → 0 < l → 0 ≤ δ → δ ≤ 1 / 2 →
      ∀ {g h : E → ℝ}, Measurable g → Measurable h →
      (∀ y, ‖g y‖ ≤ min m (l * ‖y‖)) → (∀ y, ‖h y‖ ≤ min m (l * ‖y‖)) →
      ∀ {U : E → E}, MeasurePreserving U → (∀ y, h (U y) = g y) →
      (∀ y, g y ≠ 0 → ‖U y - y‖ ≤ δ * ‖y‖) →
      ‖(∫ y : E, h y • fderiv ℝ (kernel α) (-y)) -
        (∫ y : E, g y • fderiv ℝ (kernel α) (-y))‖ ≤
        C * δ * (m ^ (1 - α) * l ^ α) := by
  obtain ⟨B, hB, h⟩ := exists_kernelDerivative_bound ha hu
  have h1 (z : E) (hz : z ≠ 0) :
      ‖fderiv ℝ (kernel α) z‖ ≤ B ^ 2 * ‖z‖ ^ (-(2 + α)) := by
    have h' := h 1 z hz
    rw [norm_iteratedFDeriv_one, Nat.cast_one, show 1 + α + 1 = 2 + α by ring] at h'
    simpa using h'
  have h2 (z : E) (hz : z ≠ 0) :
      ‖iteratedFDeriv ℝ 2 (kernel α) z‖ ≤ B ^ 3 * 2 * ‖z‖ ^ (-(3 + α)) := by
    have h' := h 2 z hz
    rw [Nat.cast_ofNat, show 1 + α + 2 = 3 + α by ring] at h'
    norm_num [Nat.factorial] at h' ⊢
    exact h'
  let K := B ^ 3 * 2 * (1 / 2 : ℝ) ^ (-(3 + α)) * derivativeWeightConstant α
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro m l δ hm hl hd hd' g h mg mh bg bh U hp hg hU
  exact (time_estimate ha hu (by positivity : 0 < B ^ 3 * 2) h1 h2 hm hl hd hd'
    mg mh bg bh hp hg hU).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 K) hd)
      (by positivity))

end Gsqg.Plane.Exterior
