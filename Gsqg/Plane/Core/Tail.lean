module

public import Gsqg.Plane.Core.Packets
public import Gsqg.Plane.Exterior.TimeMeasure
public import Gsqg.Plane.Local.Kernel

/-!
# Uniform speed of a transported normalized tail

The first wave sees all ordinary packets as a single source supported
initially in a fixed disk in the normalized coordinates. Its amplitude
and mass are controlled independently of the later deformation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

namespace Gsqg.Plane.Core

variable {α T t : ℝ} {v Φ Ψ : Velocity}

def Flow.homeomorph (h : Flow T v Φ Ψ) (ht : t ∈ Icc 0 T) : Point ≃ₜ Point where
  toFun := Φ t
  invFun := Ψ t
  left_inv := h.left t ht
  right_inv := h.right t ht
  continuous_toFun := h.forward.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  continuous_invFun := h.backward.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)

theorem Flow.transported (h : Flow T v Φ Ψ) (ht : t ∈ Icc 0 T)
    {q : Field} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ContDiff ℝ ∞ (q ∘ Ψ t) ∧ HasCompactSupport (q ∘ Ψ t) := by
  refine ⟨hq.comp ?_,hc.comp_homeomorph (h.homeomorph ht).symm⟩
  exact h.backward.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
    (fun _ => ⟨ht,trivial⟩)

theorem Flow.mass (h : Flow T v Φ Ψ) (ht : t ∈ Icc 0 T) (q : Field) :
    (∫ y : E, ‖q (Ψ t (Local.L.symm y))‖) = ∫ z : Point, ‖q z‖ := by
  have h₁ := Exterior.measurePreserving_L.integral_comp
    Local.L.toHomeomorph.measurableEmbedding (fun y : E => ‖q (Ψ t (Local.L.symm y))‖)
  have h₂ := (h.preserving t ht).integral_comp
    (h.homeomorph ht).measurableEmbedding (fun z : Point => ‖q (Ψ t z)‖)
  rw [← h₁]
  simp only [Local.L.symm_apply_apply]
  rw [← h₂]
  simp only [h.left t ht _]

def tailCost (α : ℝ) : ℝ :=
  ‖Local.L.symm.toContinuousLinearMap‖ *
    (velocityConstant α * (1 + volume.real (closedBall (0 : Point) (Real.pi / 2))))

variable {a : StripSpace.Parameters}

theorem Box.compact_rest (h : Box a) (x : a.enlarge.space) (j : ℕ) :
    HasCompactSupport (rest a x j) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point) (Real.pi / 2))
    (fun z hz => mem_closedBall_zero_iff.mpr (h.rest_support x j z hz))

theorem Box.mass_rest (h : Box a) (x : a.enlarge.space) (j : ℕ) :
    (∫ z : Point, ‖rest a x j z‖) ≤ volume.real (closedBall (0 : Point) (Real.pi / 2)) := by
  let B := closedBall (0 : Point) (Real.pi / 2)
  have hi : Integrable (B.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb (z : Point) : ‖rest a x j z‖ ≤ B.indicator (fun _ => (1 : ℝ)) z := by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, Real.norm_of_nonneg (h.rest_range x j z).1]
      exact h.rest_le_one x j z
    · have he : rest a x j z = 0 := by
        by_contra he
        exact hz (mem_closedBall_zero_iff.mpr (h.rest_support x j z he))
      rw [he,norm_zero,indicator_of_notMem hz]
  exact (integral_mono ((h.rest_smooth x j).continuous.integrable_of_hasCompactSupport
    (h.compact_rest x j)).norm hi hb).trans_eq
    (integral_indicator_one measurableSet_closedBall)

theorem Box.velocity_rest (h : Box a) (x : a.enlarge.space) (j : ℕ)
    (hf : Flow T v Φ Ψ) (ht : t ∈ Icc 0 T) (z : Point) :
    ‖Local.K a.α (rest a x j ∘ Ψ t) z‖ ≤ tailCost a.α := by
  obtain ⟨hs,hc⟩ := hf.transported ht (h.rest_smooth x j) (h.compact_rest x j)
  let f : Data := (hc.comp_homeomorph Local.L.symm.toHomeomorph).toSchwartzMap
    (hs.comp Local.L.symm.contDiff)
  have he (y : E) : f y = rest a x j (Ψ t (Local.L.symm y)) := rfl
  have hp : Local.pull f = rest a x j ∘ Ψ t := by
    funext y
    rw [Local.pull,he,Local.L.symm_apply_apply]
    rfl
  have hm (y : E) : ‖f y‖ ≤ 1 := by
    rw [he,Real.norm_of_nonneg (h.rest_range x j _).1]
    exact h.rest_le_one x j _
  have hi : (∫ y : E, ‖f y‖) ≤ volume.real (closedBall (0 : Point) (Real.pi / 2)) :=
    (hf.mass ht (rest a x j)).trans_le (h.mass_rest x j)
  rw [← hp,Local.K_pull]
  refine (Local.L.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_velocity_le h.αpos h.αlt f hm _).trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (add_le_add_right hi _)
    (velocityConstant_pos h.αpos h.αlt).le

end Gsqg.Plane.Core
