module

public import Gsqg.Plane.Recovery.OldKernel
public import Gsqg.StripGevrey
public import Gsqg.VelocityPhysical

@[expose] public section

/-!
# The smooth remainder of the plane kernel

Normalize by the sum of the cutoff length and the distance to the origin.
At this scale the periodic error minus its analytic part agrees locally
with the plane remainder. Scaling back gives a global estimate with a
constant independent of the length. No periodization of the source is used.
-/

noncomputable section
open Set Filter Metric Real
open scoped Topology ContDiff

namespace Gsqg.Plane.Recovery.Far

open MovingFrame StripTrace

variable {α C d : ℝ} {ρ : ℝ → ℝ} {z : Point}

def kernel (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) : Point → Point :=
  HeatAnalytic.plane α - VelocityPhysical.cutoff α ρ d

def field (α : ℝ) (ρ : ℝ → ℝ) (d ν : ℝ) (f : Field) : Point → Point :=
  ν • Kernel.convolve (kernel α ρ d) f

private theorem unit : dot (1,0) (1,0) = 1 := by norm_num [dot]

private theorem cutoff_eq (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) :
    VelocityPhysical.cutoff α ρ d =
      Kernel.velocity (HeatCutoff.localized α ρ d (1,0)) := by
  unfold VelocityPhysical.cutoff
  congr 1
  funext x
  simp [HeatCutoff.localized, Kernel.potential, HeatAnalytic.planePotential,
    transpose_apply, J_apply, dot, mul_assoc]

theorem kernel_odd (he : ∀ x, ρ (-x) = ρ x) (α d : ℝ) (z : Point) :
    kernel α ρ d (-z) = -kernel α ρ d z := by
  rw [kernel,Pi.sub_apply,Pi.sub_apply,HeatCutoff.plane_odd,VelocityPhysical.cutoff,
    Kernel.velocity_odd α (HeatKernel.coefficient α) he]
  abel

theorem kernel_near (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d)
    (hz : Kernel.radius z < d/2) (α : ℝ) :
    kernel α ρ d =ᶠ[𝓝 z] fun _ => 0 := by
  have hr : Continuous Kernel.radius := by unfold Kernel.radius; fun_prop
  have h : HeatCutoff.localized α ρ d (1,0) =ᶠ[𝓝 z] HeatAnalytic.planePotential α := by
    filter_upwards [hr.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    exact HeatCutoff.localized_near hc unit hd hy α
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [kernel,Pi.sub_apply,cutoff_eq,HeatAnalytic.plane,Kernel.velocity,hy,sub_self]

private theorem velocity_smooth {G : Field} (hg : ContDiffAt ℝ ∞ G z) :
    ContDiffAt ℝ ∞ (Kernel.velocity G) z := by
  have h := hg.fderiv_right (m := ∞) (by simp)
  exact (h.clm_apply (contDiffAt_const (c := ((0,1) : Point)))).neg.prodMk
    (h.clm_apply (contDiffAt_const (c := ((1,0) : Point))))

theorem kernel_smooth (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d) (α : ℝ) :
    ContDiff ℝ ∞ (kernel α ρ d) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
      (kernel_near hc hd (by simpa [Kernel.radius] using half_pos hd) α)
  rw [kernel,cutoff_eq]
  exact (velocity_smooth (HeatCutoff.plane_smooth α hx)).sub
    (velocity_smooth (HeatCutoff.localized_smooth hc α d (1,0) hx))

theorem kernel_free (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d) (α : ℝ) (x : Point) :
    Free (kernel α ρ d) x := by
  by_cases hx : x = 0
  · subst x
    have h : Free (fun _ => (0 : Point)) 0 := ⟨differentiableAt_const _,by simp⟩
    exact h.congr (kernel_near hc hd (by simpa [Kernel.radius] using half_pos hd) α)
  rw [kernel,cutoff_eq]
  exact (curl_free (HeatCutoff.plane_smooth α hx)).sub
    (curl_free (HeatCutoff.localized_smooth hc α d (1,0) hx))

private theorem normalized_eq (hα : 0 < α) (h1 : α < 1) (ρ : ℝ → ℝ) (d : ℝ)
    (hz : ‖z‖ ≤ 3*π/2) :
    kernel α ρ d =ᶠ[𝓝 z] HeatCutoff.error α ρ d (1,0) - HeatAnalytic.regular α := by
  filter_upwards [isOpen_ball.mem_nhds (HeatRegularity.box_mem hz)] with x hx
  rw [kernel,cutoff_eq,HeatCutoff.error,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    HeatCutoff.kernel_all hα h1 hx]
  abel

private theorem normalized_bound (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {d : ℝ}, 0 < d → ∀ z : Point, d + Kernel.radius z = 1 →
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n (kernel α ρ d) z‖ ≤ A^(n+1) * (n.factorial:ℝ)^2 := by
  obtain ⟨B,hB,hb⟩ := HeatGevrey.error_bound hα h1 hc
  obtain ⟨D,hD,hg⟩ := HeatAnalytic.kernel_bounds hα h1
  let A := 1 + B + D
  have ha : 1 ≤ A := by unfold A; linarith
  have hbA : B ≤ A := by unfold A; linarith
  have hdA : D ≤ A := by unfold A; linarith
  refine ⟨A,ha,?_⟩
  intro d hd x hx n
  have hr := Kernel.norm_le_radius x
  have hu : d ≤ 1 := by linarith [norm_nonneg x]
  have hz : ‖x‖ ≤ 3*π/2 := by linarith [Real.two_le_pi]
  have hbox := isOpen_ball.mem_nhds (HeatRegularity.box_mem hz)
  have he := (HeatCutoff.error_smooth hα h1 hc d (1,0)).contDiffAt hbox
  have hf := (HeatAnalytic.regular_smooth hα h1).contDiffAt hbox
  have hl := hb hd hu unit x hz n
  rw [hx, Real.one_rpow, mul_one] at hl
  rw [((normalized_eq hα h1 ρ d hz).iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_sub_apply (he.of_le (by simp)) (hf.of_le (by simp))]
  refine (norm_sub_le _ _).trans ((add_le_add hl (hg x hz n).1).trans ?_)
  have hn : (n.factorial : ℝ) ≤ (n.factorial:ℝ)^2 :=
    le_self_pow₀ (by exact_mod_cast Nat.factorial_pos n) (by norm_num)
  rw [pow_succ B n,pow_succ D n,pow_succ A n]
  calc
    _ ≤ A^n * B * (n.factorial:ℝ)^2 + A^n * D * (n.factorial:ℝ)^2 := by gcongr
    _ = A^n * (B+D) * (n.factorial:ℝ)^2 := by ring
    _ ≤ _ := by
      have : B + D ≤ A := by unfold A; linarith
      gcongr

theorem kernel_scale (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) {r : ℝ} (hr : 0 < r) (x : Point) :
    kernel α ρ (r*d) (r • x) = r^(-1-α) • kernel α ρ d x := by
  rw [kernel,kernel,Pi.sub_apply,Pi.sub_apply,Old.plane_scale α hr,
    VelocityPhysical.cutoff,VelocityPhysical.cutoff,
    show (r*d)⁻¹ = d⁻¹ / r by rw [mul_inv_rev,div_eq_mul_inv],
    Kernel.velocity_scale _ _ _ _ hr,smul_sub]

/-- The bound applies to every positive cutoff length on the full plane,
including the origin and the transition annulus. -/
theorem kernel_bounds (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {d : ℝ}, 0 < d → ∀ x : Point, ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (kernel α ρ d) x‖ ≤
        A^(n+1) * (n.factorial:ℝ)^2 * (d + Kernel.radius x)^(-1-α-n) := by
  obtain ⟨A,hA,ha⟩ := normalized_bound hα h1 hc
  refine ⟨A,hA,?_⟩
  intro d hd x n
  let r := (d + Kernel.radius x)⁻¹
  have hp := add_pos_of_pos_of_nonneg hd ((norm_nonneg x).trans (Kernel.norm_le_radius x))
  have hr : 0 < r := inv_pos.mpr hp
  let P : Mat := r • ContinuousLinearMap.id ℝ Point
  let Q : Mat := r^(1+α) • ContinuousLinearMap.id ℝ Point
  have hP : ‖P‖ = r := by
    rw [show P = _ from rfl,norm_smul,ContinuousLinearMap.norm_id,mul_one,Real.norm_of_nonneg hr.le]
  have hQ : ‖Q‖ = r^(1+α) := by
    rw [show Q = _ from rfl,norm_smul,ContinuousLinearMap.norm_id,mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hs : kernel α ρ d = Q ∘ kernel α ρ (r*d) ∘ P := by
    funext y
    change _ = r^(1+α) • kernel α ρ (r*d) (r • y)
    rw [kernel_scale α ρ d hr,← mul_smul,← Real.rpow_add hr,
      show 1+α+(-1-α) = 0 by ring,Real.rpow_zero,one_smul]
  have hm : r*d + Kernel.radius (P x) = 1 := by
    change r*d + Kernel.radius (r • x) = 1
    rw [Kernel.radius_smul hr,← mul_add]
    exact inv_mul_cancel₀ hp.ne'
  have hpow : r^(1+α) * r^n = (d + Kernel.radius x)^(-1-α-(n:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr]
    unfold r
    rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le,show -(1+α+(n:ℝ)) = -1-α-n by ring]
  rw [hs,← hpow]
  refine (StripGevrey.comp_bound isOpen_univ (kernel_smooth hc (mul_pos hr hd) α).contDiffOn
    P Q (mem_univ (P x)) n).trans ?_
  rw [hP,hQ]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ha (mul_pos hr hd) (P x) hm n) (by positivity : 0 ≤ r^n))
    (by positivity : 0 ≤ r^(1+α))).trans_eq ?_
  ring

end Gsqg.Plane.Recovery.Far
