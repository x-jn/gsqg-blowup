module

public import Gsqg.StripVelocityMatrix

@[expose] public section

/-!
# Uniform bounds for spatial derivatives of the sampled velocity kernel

Joint rescaling in space and reciprocal cutoff reduces the estimate to
the unit sphere. Each spatial derivative lowers the degree by one.
-/

noncomputable section

namespace Gsqg.Plane.RealStrip.Sample

open Set Filter Metric
open MatrixContinuity (Plane)
open scoped Topology ContDiff

private theorem scaled_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Plane → E} {p : ℝ} (n : ℕ)
    (hj : ∀ σ z, z ≠ 0 → ContDiffAt ℝ ∞ F.uncurry (σ,z))
    (hs : ∀ σ z, 1 < σ * ‖z‖ → F σ =ᶠ[𝓝 z] 0)
    (ht : ∀ σ {r : ℝ}, 0 < r → ∀ z, F (σ/r) (r • z) = r ^ p • F σ z) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ z : Plane, z ≠ 0 →
      ‖iteratedFDeriv ℝ n (F σ) z‖ ≤ K * ‖z‖ ^ (p - (n : ℝ)) := by
  induction n generalizing E p with
  | zero =>
    have hc : ContinuousOn F.uncurry (Icc 0 1 ×ˢ sphere (0 : Plane) 1) := by
      rintro ⟨σ,z⟩ ⟨_,hz⟩
      apply (hj σ z _).continuousAt.continuousWithinAt
      rintro rfl
      simp at hz
    obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
    have hk : 0 < max 1 K := lt_max_of_lt_left zero_lt_one
    refine ⟨_,hk,fun σ hσ z hz => ?_⟩
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero]
    by_cases hcut : 1 < σ * ‖z‖
    · rw [(hs _ _ hcut).eq_of_nhds,Pi.zero_apply,norm_zero]
      positivity
    have hn := norm_pos_iff.mpr hz
    let w := ‖z‖⁻¹ • z
    have hw : w ∈ sphere (0 : Plane) 1 := by
      rw [mem_sphere,dist_zero_right]
      unfold w
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
    have hb : ‖F (σ * ‖z‖) w‖ ≤ max 1 K :=
      (hK (σ * ‖z‖,w) ⟨⟨by positivity,le_of_not_gt hcut⟩,hw⟩).trans (le_max_right _ _)
    have he := ht (σ * ‖z‖) hn w
    rw [mul_div_cancel_right₀ _ hn.ne',show ‖z‖ • w = z from smul_inv_smul₀ hn.ne' _] at he
    rw [he,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  | succ n ih =>
    let D := fun σ => fderiv ℝ (F σ)
    have hd : ∀ σ z, z ≠ 0 → ContDiffAt ℝ ∞ D.uncurry (σ,z) := by
      intro σ z hz
      refine ContDiffAt.fderiv_succ (f := fun w : ℝ × Plane => F w.1) (g := Prod.snd)
        ?_ (by fun_prop)
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ by simp]
      exact (hj σ z hz).comp ((σ,z),z) (g := F.uncurry)
        (f := fun w : (ℝ × Plane) × Plane => (w.1.1,w.2))
        (show ContDiffAt ℝ ∞ (fun w : (ℝ × Plane) × Plane => (w.1.1,w.2)) ((σ,z),z) by fun_prop)
    have hds : ∀ σ z, 1 < σ * ‖z‖ → D σ =ᶠ[𝓝 z] 0 := by
      intro σ z hz
      simpa only [D,fderiv_zero] using (hs σ z hz).fderiv (𝕜 := ℝ)
    have hdt : ∀ σ {r : ℝ}, 0 < r → ∀ z, D (σ/r) (r • z) = r ^ (p-1) • D σ z := by
      intro σ r hr z
      have he : (fun w => F (σ/r) (r • w)) = r ^ p • F σ := funext (ht σ hr)
      have h := congrArg (fun g => fderiv ℝ g z) he
      rw [fderiv_comp_smul,fderiv_const_smul_field,Pi.smul_apply] at h
      unfold D
      rw [Real.rpow_sub_one hr.ne',div_eq_inv_mul (r ^ p) r,mul_smul,← h,inv_smul_smul₀ hr.ne']
    obtain ⟨K,hK,hb⟩ := ih hd hds hdt
    refine ⟨K,hK,fun σ hσ z hz => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,Nat.cast_succ,show p - (n + 1 : ℝ) = p - 1 - n by ring]
    exact hb σ hσ z hz

/-- Spatial decay is uniform in the nonnegative reciprocal cutoff, including zero. -/
theorem decay {ρ : ℝ → ℝ} {C : ℝ} (hρ : HeatCutoff.Cutoff ρ C) (α : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ z : MatrixContinuity.Plane, z ≠ 0 →
      ‖iteratedFDeriv ℝ n (Gsqg.StripVelocityMatrix.J ρ α σ) z‖ ≤
        K * ‖z‖ ^ (-1-α-(n : ℝ)) :=
  scaled_decay n (fun σ _ hz => Gsqg.StripVelocityMatrix.J_joint hρ α σ hz)
    (Kernel.velocity_support α (HeatKernel.coefficient α) (fun t ht => hρ.support t ht.le))
    (fun σ _ hr => Kernel.velocity_scale α (HeatKernel.coefficient α) ρ σ hr)

end Gsqg.Plane.RealStrip.Sample
