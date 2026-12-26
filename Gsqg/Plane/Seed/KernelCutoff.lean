module

public import Gsqg.Plane.Seed.KernelBounds

/-!
# Removing the long horizontal cutoff

Outside a square of radius H, the velocity singularity at exponent α
is controlled by the one at α/2 with a gain H^(-α/2). The derivative
error is integrable even on the whole plane, with a gain H^(-α).
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Seed.SlabKernel

open Kernel (singular radius norm_le_radius)
open GevreyBump (ρ)
open LevelVelocity (Kd)

variable {α C H d : ℝ}

/-- The radius in the tail estimate is chosen before the cutoff. -/
theorem radius_for_error (C : ℝ) (ha : 0 < α) {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ C * H ^ (-α) ≤ ε := by
  have h := (tendsto_rpow_neg_atTop ha).const_mul C
  rw [mul_zero] at h
  obtain ⟨H,hH,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually (gt_mem_nhds he))).exists
  exact ⟨H,hH,le_of_lt hb⟩

theorem weaker (ha : 0 < α) (hH : 0 < H) {z : Point} (hz : H ≤ ‖z‖) :
    singular α z ≤ H ^ (-(α/2)) * singular (α/2) z := by
  have hr := hz.trans (norm_le_radius z)
  have hp := hH.trans_le hr
  rw [singular,singular,show -1-α = -(α/2) + (-1-α/2) by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hH hr (by linarith)) (by positivity)

theorem Bounds.cut_point (h : Bounds α C) (ha : 0 < α) (hH : 0 < H)
    (hd : 4 * H ≤ d) (z : Point) :
    ‖J α d⁻¹ z - J α 0 z‖ ≤ (2*C*H^(-(α/2))) * singular (α/2) z := by
  have hd' : 0 < d := by linarith
  have hC := h.pos
  rcases le_total H ‖z‖ with hz|hz
  · refine ((norm_sub_le _ _).trans
      (add_le_add (h.size _ (inv_pos.mpr hd').le z) (h.size _ le_rfl z))).trans ?_
    rw [← two_mul,← mul_assoc,mul_assoc (2*C)]
    exact mul_le_mul_of_nonneg_left (weaker ha hH hz) (by positivity)
  · rw [(agree α hd' (show ‖z‖ < d/2 by linarith)).eq_of_nhds,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (Kernel.singular_nonneg _ _)

theorem Bounds.truncate (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, ∀ {W : Field}, Layer 2 W → ∀ x,
      ‖Kd ρ α d W x - Kernel.convolve (J α 0) W x‖ ≤ ε := by
  have hp : 0 < α / 2 := by positivity
  obtain ⟨H,hH,hsmall⟩ := radius_for_error (2*C*(mass (α/2)*2)) hp he
  filter_upwards [eventually_ge_atTop (4*H)] with d hd W hW x
  have hd' : 0 < d := by linarith
  have hC := h.pos
  have h₂ : (1:ℝ) ≤ 2 := by norm_num
  change ‖Kernel.convolve (J α d⁻¹) W x - Kernel.convolve (J α 0) W x‖ ≤ ε
  rw [Kernel.convolve_eq,Kernel.convolve_eq,← integral_sub
    (h.integral ha hu h₂ hW (inv_pos.mpr hd').le x).1 (h.integral ha hu h₂ hW le_rfl x).1]
  obtain ⟨hi,hb⟩ := integral_weight hp (by linarith : α / 2 < 1) h₂ x
  let D := 2*C*H^(-(α/2))
  have hD : 0 ≤ D := by unfold D; positivity
  have hz (z : Point) :
      ‖W z • J α d⁻¹ (x-z) - W z • J α 0 (x-z)‖ ≤ D * weight (α/2) 2 x z := by
    rw [← smul_sub]
    by_cases hy : |z.2| ≤ 2
    · rw [weight_eq _ x hy,norm_smul,Real.norm_of_nonneg (hW.range z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hW.range z).2).trans (h.cut_point ha hH hd _)
    · rw [hW.support z (le_of_not_ge hy),zero_smul,norm_zero]
      exact mul_nonneg hD (weight_nonneg ..)
  refine (norm_integral_le_of_norm_le (hi.const_mul D) (ae_of_all _ hz)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb hD).trans ((show D * (mass (α/2) * 2) =
    2*C*(mass (α/2)*2)*H^(-(α/2)) by unfold D; ring).le.trans hsmall)

theorem Bounds.grad_cut_point (h : Bounds α C) (ha : 0 < α) (hH : 0 < H)
    (hd : 4 * H ≤ d) (z : Point) :
    ‖fderiv ℝ (J α 0) (-z) - fderiv ℝ (J α d⁻¹) (-z)‖ ≤
      (2*C) * Kernel.tail α H z := by
  have hd' : 0 < d := by linarith
  have hC := h.pos
  by_cases hz : H < ‖z‖
  · have hp : 0 < ‖-z‖ := by rw [norm_neg]; exact hH.trans hz
    have hb (σ : ℝ) (hσ : 0 ≤ σ) :
        ‖fderiv ℝ (J α σ) (-z)‖ ≤ C * ‖z‖ ^ (-2 - α) := by
      refine (h.grad _ hσ _ (norm_pos_iff.mp hp)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hH.trans hz) ?_ (by linarith)) hC.le)
      simpa only [norm_neg] using norm_le_radius (-z)
    rw [Kernel.tail,indicator_of_mem (show ‖z‖ ∈ Ioi H from hz),mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _ le_rfl) (hb _ (inv_pos.mpr hd').le))
  · have he := agree α hd' (show ‖-z‖ < d/2 by rw [norm_neg]; linarith)
    rw [he.fderiv_eq,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (Kernel.tail_nonneg ..)

end Gsqg.Plane.Seed.SlabKernel
