module

public import Gsqg.Plane.Exterior.Coordinates
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous dependence of the exterior velocity increments

Only pointwise continuous parameter dependence and a uniform amplitude
bound are required. At a fixed field point we use the integrable kernel
difference. Its spatial modulus is uniform in the parameter.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace Gsqg.Plane.Exterior

open Local

theorem continuous_eval_data : Continuous fun p : Data × E => p.1 p.2 :=
  ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ E ℝ).continuous.comp
    (continuous_fst (X := Data) (Y := E))).eval continuous_snd

theorem data_uniform {X : Type} [TopologicalSpace X] [CompactSpace X]
    {g : X → Data} (hg : Continuous g) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y, ‖g x y - g x 0‖ ≤ M := by
  have hs : Continuous (fun x => SchwartzMap.seminorm ℝ 0 0 (g x)) :=
    (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 0).comp hg
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨2 * |B| + 1, by positivity, fun x y => ?_⟩
  have hb : SchwartzMap.seminorm ℝ 0 0 (g x) ≤ B :=
    (le_abs_self _).trans (hB x (mem_univ _))
  exact (norm_sub_le _ _).trans ((add_le_add
    ((g x).norm_le_seminorm ℝ y) ((g x).norm_le_seminorm ℝ 0)).trans (by linarith [le_abs_self B]))

variable {α : ℝ}

private theorem continuous_centered_at_fixed (ha : 0 < α) (hu : α < 1)
    {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → E → ℝ} {M : ℝ}
    (hc : ∀ y, Continuous fun x => g x y) (hm : ∀ x, Measurable (g x))
    (hM : ∀ x y, ‖g x y‖ ≤ M) (z : E) :
    Continuous (fun x => centeredVelocity α (g x) z) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun x y => g x y • kernelIncrement α z 0 y)
    (fun y => M * ‖kernelIncrement α z 0 y‖) ?_ ?_
    ((kernelIncrement_integrable ha hu z 0).norm.const_mul M) ?_
  · exact Eventually.of_forall fun x' =>
      (smul_kernelIncrement_integrable ha hu (hm x') (hM x') z 0).aestronglyMeasurable
  · refine Eventually.of_forall fun x' => Eventually.of_forall fun y => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM x' y) (norm_nonneg _)
  · exact Eventually.of_forall fun y => ((hc y).tendsto x).smul tendsto_const_nhds

/-- Joint continuity of the exterior velocity in the trial family and in
the physical product coordinates. -/
theorem continuous_inc (ha : 0 < α) (hu : α < 1)
    {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → E → ℝ} {M : ℝ}
    (hc : ∀ y, Continuous fun x => g x y) (hm : ∀ x, Measurable (g x))
    (hM : ∀ x y, ‖g x y‖ ≤ M) :
    Continuous fun p : X × Point => inc α (g p.1) p.2 := by
  have hall : Continuous (fun p : X × Point => centeredVelocity α (g p.1) (L p.2)) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hfix := (continuous_centered_at_fixed ha hu hc hm hM (L p.2)).comp
      (continuous_fst (X := X) (Y := Point))
    refine (hfix.tendsto p).congr_dist ?_
    have hmod : Continuous fun q : X × Point =>
        incrementConstant α * M * ‖L p.2 - L q.2‖ ^ (1 - α) :=
      continuous_const.mul ((continuous_const.sub (L.continuous.comp continuous_snd)).norm.rpow_const
        (fun _ => Or.inr (sub_nonneg.mpr hu.le)))
    have hlim : Tendsto (fun q : X × Point =>
        incrementConstant α * M * ‖L p.2 - L q.2‖ ^ (1 - α)) (𝓝 p) (𝓝 0) := by
      simpa only [sub_self, norm_zero, Real.zero_rpow (sub_pos.mpr hu).ne', mul_zero]
        using hmod.tendsto p
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hlim
    rw [dist_eq_norm]
    exact norm_centeredVelocity_sub_le ha hu (hm q.1) (hM q.1) (L p.2) (L q.2)
  exact L.symm.continuous.comp hall

end Gsqg.Plane.Exterior
