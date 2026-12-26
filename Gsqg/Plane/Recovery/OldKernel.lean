module

public import Gsqg.HeatCutoff

@[expose] public section

/-!
# The homogeneous velocity kernel on the full plane

The analytic estimate on the unit circle suffices at every distance from
the origin.  Scaling the derivative as a continuous linear map allows us
to transfer the bound with no loss in the order of differentiation.
-/

noncomputable section

open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old
open HeatAnalytic

theorem plane_smooth (α : ℝ) {z : Point} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (plane α) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (planePotential α)) z :=
    (HeatCutoff.plane_smooth α hz).fderiv_right (by simp)
  exact (hd.clm_apply (contDiffAt_const (c := ((0,1) : Point)))).neg.prodMk
    (hd.clm_apply (contDiffAt_const (c := ((1,0) : Point))))

private theorem norm_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ y, f (a • y) = c • f y) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n f (a • x)‖ = c / a^n * ‖iteratedFDeriv ℝ n f x‖ := by
  induction n generalizing E c with
  | zero =>
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, h, norm_smul,
      Real.norm_of_nonneg hc.le, pow_zero, div_one]
  | succ n ih =>
    have hd (y : Point) : fderiv ℝ f (a • y) = (c / a) • fderiv ℝ f y := by
      have he : (fun z => f (a • z)) = c • f := funext h
      have hg := congrArg (fun g => fderiv ℝ g y) he
      rw [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at hg
      rw [div_eq_inv_mul, mul_smul, ← hg, inv_smul_smul₀ ha.ne']
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      ih (div_pos hc ha) hd, pow_succ]
    ring

theorem plane_scale (α : ℝ) {a : ℝ} (ha : 0 < a) (y : Point) :
    plane α (a • y) = a ^ (-1 - α) • plane α y := by
  have hpot (σ : ℝ) :
      Kernel.potential α (HeatKernel.coefficient α) (fun _ => 1) σ = planePotential α := by
    funext z
    simp [Kernel.potential, planePotential]
  have hs := Kernel.velocity_scale α (HeatKernel.coefficient α) (fun _ => 1) 0 ha y
  rw [hpot, hpot] at hs
  exact hs

theorem plane_bounds {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point, z ≠ 0 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (plane α) z‖ ≤
        C^(n+1) * n.factorial * Kernel.radius z ^ (-1-α-n) := by
  obtain ⟨C, hC, hk⟩ := kernel_bounds ha hu
  refine ⟨C, hC, fun z hz n => ?_⟩
  have hr := Kernel.radius_pos hz
  let y : Point := (Kernel.radius z)⁻¹ • z
  have hy : Kernel.radius y = 1 := by
    rw [show y = (Kernel.radius z)⁻¹ • z from rfl, Kernel.radius_smul (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  have hyne : y ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hz
  have hyn : ‖y‖ ≤ 3 * π / 2 :=
    (Kernel.norm_le_radius y).trans (by rw [hy]; linarith [Real.two_le_pi])
  have h := (le_add_of_nonneg_right (norm_nonneg _)).trans ((hk y hyn n).2 hyne)
  rw [hy, Real.one_rpow, mul_one] at h
  have he := norm_homogeneous hr (Real.rpow_pos_of_pos hr (-1-α)) (plane_scale α hr) n y
  rw [show Kernel.radius z • y = z from smul_inv_smul₀ hr.ne' z] at he
  rw [he, Real.rpow_sub hr (-1-α) n, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end Gsqg.Plane.Recovery.Old
