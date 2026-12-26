module

public import Gsqg.Plane.Local.Velocity

/-!
# Compactly supported families transported by a common flow

The compact set used for the weighted estimate is the image of the
common initial support under a single forward map. The bound can depend
on that map and its inverse. It is uniform in the index of the family.
-/

@[expose] public section
noncomputable section

open Set Function
open scoped ContDiff

namespace Gsqg.Plane.Core.Terminal

variable {ι : Type*} {u : ι → Field} {s : Set Point} {A : ℝ}
  {Φ Ψ : Point → Point}

theorem support_transport (hi : LeftInverse Φ Ψ)
    (hs : ∀ i, support (u i) ⊆ s) (i : ι) :
    support (u i ∘ Ψ) ⊆ Φ '' s :=
  fun z hz => ⟨Ψ z, hs i hz, hi z⟩

/-- The chain rule costs the norm of the inverse differential only on the
transported compact set. The same compact set bounds the polynomial weight
required by the planar velocity estimate. -/
theorem weighted_transport (hc : IsCompact s) (hs : ∀ i, support (u i) ⊆ s)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hA : ∀ i z, ‖fderiv ℝ (u i) z‖ ≤ A)
    (hΦ : Continuous Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hi : LeftInverse Φ Ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i z, Local.W 2 z * ‖fderiv ℝ (u i ∘ Ψ) z‖ ≤ B := by
  have hK := hc.image hΦ
  obtain ⟨D,hD⟩ := hK.bddAbove_image
    ((Local.continuous_W 2).mul (hΨ.continuous_fderiv (by simp)).norm).continuousOn
  refine ⟨|D| * |A|, by positivity, fun i z => ?_⟩
  by_cases hz : z ∈ Φ '' s
  · have hw : Local.W 2 z * ‖fderiv ℝ Ψ z‖ ≤ |D| :=
      (hD (mem_image_of_mem _ hz)).trans (le_abs_self D)
    rw [fderiv_comp z ((hu i).differentiable (by simp) (Ψ z))
      (hΨ.differentiable (by simp) z)]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (Local.W_nonneg _ _)).trans ?_
    rw [mul_comm ‖fderiv ℝ (u i) (Ψ z)‖, ← mul_assoc]
    exact mul_le_mul hw ((hA _ _).trans (le_abs_self A)) (norm_nonneg _) (abs_nonneg _)
  · have hzero : z ∉ tsupport (u i ∘ Ψ) :=
      fun h => hz (closure_minimal (support_transport hi hs i) hK.isClosed h)
    rw [fderiv_of_notMem_tsupport ℝ hzero, norm_zero, mul_zero]
    positivity

/-- On smooth compact data the spatial differential acts directly on the
scalar. In particular the singular integral defining the velocity is
differentiable at the center. -/
theorem K_smooth {α : ℝ} (ha : 0 < α) (hb : α < 1) {q : Field}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ContDiff ℝ ∞ (Local.K α q) := by
  have h : ContDiffOn ℝ ∞ (Local.KV α (fun z => q z.2)) (Local.Slab 1) := by
    rw [contDiffOn_infty]
    exact fun n => ((Local.reg_compact 1 hq hc [] n).kv ha hb).contDiffOn zero_lt_one
  exact h.comp_contDiff (f := fun x => ((0 : ℝ),x))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨left_mem_Icc.mpr zero_le_one,trivial⟩)

theorem K_directional {α : ℝ} (ha : 0 < α) (hb : α < 1) {q : Field}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (z v : Point) :
    fderiv ℝ (Local.K α q) z v = Local.K α (fun y => fderiv ℝ q y v) z :=
  congrFun ((Local.reg_compact 1 hq hc [] 1).k_directional ha hb
    (left_mem_Icc.mpr zero_le_one) v) z

/-- A common bound for the true velocity gradients. The compact support
condition is imposed before the transport. -/
theorem K_transport_bound {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (hc : IsCompact s) (hs : ∀ i, support (u i) ⊆ s)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hA : ∀ i z, ‖fderiv ℝ (u i) z‖ ≤ A)
    (hΦ : Continuous Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hi : LeftInverse Φ Ψ) :
    ∃ B : ℝ, ∀ i z, ‖fderiv ℝ (Local.K α (u i ∘ Ψ)) z‖ ≤ B := by
  obtain ⟨D,hD,hd⟩ := weighted_transport hc hs hu hA hΦ hΨ hi
  obtain ⟨C,hC,hbnd⟩ := Local.K_bound ha hb
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C*D, fun i z => ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro v
  have h' := (hu i).comp hΨ
  have hc' := HasCompactSupport.of_support_subset_isCompact (hc.image hΦ)
    (support_transport hi hs i)
  rw [K_directional ha hb h' hc', mul_assoc]
  refine hbnd _ _ ((h'.continuous_fderiv (by simp)).clm_apply continuous_const)
    (by positivity) (fun y => ?_) z
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((fderiv ℝ (u i ∘ Ψ) y).le_opNorm v)
    (Local.W_nonneg _ _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd _ _) (norm_nonneg _)

/-- Add the smooth exterior velocity at one observation point. -/
theorem observe_bound {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (hc : IsCompact s) (hs : ∀ i, support (u i) ⊆ s)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hA : ∀ i z, ‖fderiv ℝ (u i) z‖ ≤ A)
    (hΦ : Continuous Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hi : LeftInverse Φ Ψ)
    {V : Point → Point} {z : Point} (hV : DifferentiableAt ℝ V z) :
    ∃ B : ℝ, ∀ i, ‖fderiv ℝ (Local.K α (u i ∘ Ψ) + V) z‖ ≤ B := by
  obtain ⟨B,hB⟩ := K_transport_bound ha hb hc hs hu hA hΦ hΨ hi
  refine ⟨B + ‖fderiv ℝ V z‖, fun i => ?_⟩
  have hc' := HasCompactSupport.of_support_subset_isCompact (hc.image hΦ)
    (support_transport hi hs i)
  have hk := K_smooth ha hb ((hu i).comp hΨ) hc'
  rw [fderiv_add (hk.differentiable (by simp) z) hV]
  exact (norm_add_le _ _).trans (add_le_add_left (hB _ _) _)

end Gsqg.Plane.Core.Terminal
