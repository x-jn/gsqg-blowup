module

public import Gsqg.KernelTail
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section

/-!
# Changing the smooth cutoff in (nl:gdiff)

Two cutoffs with the prescribed plateaux differ only on the annulus
1/2 ≤ |r| ≤ 1. Multiplication by the zero-height potential therefore
gives a smooth compactly supported correction. Its transform has rapid
decay with constants depending on the new cutoff and the order.
-/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ContDiff Topology

namespace Gsqg.KernelTailGeneral

variable {f ρ : ℝ → ℝ} {α : ℝ}

/-- A phase shift moves a single frequency factor to the derivative.
The compact support eliminates both boundary terms. -/
theorem parts (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (κ θ : ℝ) :
    κ * (∫ x, f x * cos (κ*x+θ)) =
      -∫ x, deriv f x * cos (κ*x+(θ-π/2)) := by
  have hv (x : ℝ) : HasDerivAt (fun t => sin (κ*t+θ)) (cos (κ*x+θ)*κ) x := by
    simpa using (((hasDerivAt_id' x).const_mul κ).add_const θ).sin
  have hc' : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by simp)
  have hi := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u' := deriv f) (v' := fun x => cos (κ*x+θ)*κ)
    (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
    (fun x _ => hv x)
    ((hf.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right)
    ((hc'.mul (by fun_prop)).integrable_of_hasCompactSupport hc.deriv.mul_right)
    ((hf.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right)
  simp only [← mul_assoc, integral_mul_const] at hi
  rw [mul_comm, hi]
  simp only [← add_sub_assoc, cos_sub_pi_div_two]

theorem rapid (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (κ θ : ℝ) (n : ℕ) :
    |κ|^n * |∫ x, f x * cos (κ*x+θ)| ≤ ∫ x, ‖iteratedDeriv n f x‖ := by
  induction n generalizing f θ with
  | zero =>
    rw [pow_zero, one_mul, iteratedDeriv_zero, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hf.continuous.integrable_of_hasCompactSupport hc).norm
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]
      exact abs_cos_le_one _)
  | succ n ih =>
    have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
    rw [pow_succ, mul_assoc, ← abs_mul, parts hf hc, abs_neg, iteratedDeriv_succ']
    exact ih hd hc.deriv _

/-- The correction compares actual product cutoffs evaluated at v=0. -/
def correction (ρ : ℝ → ℝ) (α x : ℝ) : ℝ :=
  (ρ x - GevreyBump.ρ x) * CauchyKernel.potential α (HeatKernel.coefficient α) x 0

theorem smooth (hρ : ContDiff ℝ ∞ ρ) (hp : ∀ x, |x| ≤ 1/2 → ρ x = 1) (α : ℝ) :
    ContDiff ℝ ∞ (correction ρ α) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))] with t ht
    rw [correction, hp _ ht.le, GevreyBump.cutoff.plateau _ ht.le, sub_self, zero_mul]
  · unfold correction CauchyKernel.potential
    refine (hρ.contDiffAt.sub GevreyBump.cutoff.smooth.contDiffAt).mul (contDiffAt_const.mul ?_)
    exact ((contDiffAt_id.pow 2).add contDiffAt_const).rpow_const_of_ne (by simp [hx])

theorem compact (he : ∀ x, ρ (-x) = ρ x) (hs : ∀ x, 1 ≤ x → ρ x = 0) (α : ℝ) :
    HasCompactSupport (correction ρ α) := by
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Icc (-1:ℝ) 1) ?_
  intro x hx
  refine abs_le.mp (le_of_not_ge fun h => hx ?_)
  have hρ : ρ x = 0 := by
    rcases le_total 0 x with h'|h'
    · exact hs x (by rwa [abs_of_nonneg h'] at h)
    · rw [← he]
      exact hs (-x) (by rwa [abs_of_nonpos h'] at h)
  rw [correction, hρ, GevreyBump.cutoff.support x h, sub_self, zero_mul]

/-- Integrability of the reference unit cutoff before changing the
cutoff. The compact support is used only after local integrability
of the singular potential has been established. -/
theorem reference_integrable (hα : 0 < α) (h1 : α < 1) (κ : ℝ) :
    Integrable (fun r => cos (κ*r) *
      CauchyKernel.cutoff GevreyBump.ρ 1 α (HeatKernel.coefficient α) r 0) := by
  let F := fun r => KernelInfinity.plane α 0 r * cos (κ*r)
  have hi : IntegrableOn F (Icc (-1) 1) :=
    KernelInfinity.truncated_integrable hα h1 zero_le_one 0 κ
  have h : Integrable (fun r => F r * GevreyBump.ρ r) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Icc (-1:ℝ) 1) ?_).mp ?_
    · intro x hx
      refine abs_le.mp (le_of_not_ge fun h => hx ?_)
      exact mul_eq_zero_of_right _ (GevreyBump.cutoff.support x h)
    · exact hi.mul_bdd (c := 1) GevreyBump.measurable.aestronglyMeasurable
        (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact GevreyBump.abs_le _)
  refine h.congr (ae_of_all _ fun r => ?_)
  simp only [F, KernelInfinity.plane, KernelInfinity.coeff, CauchyKernel.cutoff,
    div_one, GevreyBump.cutoff.plateau 0 (by norm_num)]
  ring

theorem change_cutoff (hρ : ContDiff ℝ ∞ ρ) (he : ∀ x, ρ (-x) = ρ x)
    (hp : ∀ x, |x| ≤ 1/2 → ρ x = 1) (hs : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hα : 0 < α) (h1 : α < 1) (κ : ℝ) :
    (∫ r, cos (κ*r) * CauchyKernel.cutoff ρ 1 α (HeatKernel.coefficient α) r 0) =
      (∫ r, cos (κ*r) * CauchyKernel.cutoff GevreyBump.ρ 1 α (HeatKernel.coefficient α) r 0)
        + ∫ r, correction ρ α r * cos (κ*r) := by
  have hc := compact he (fun x hx => hs x (hx.trans (le_abs_self x))) α
  have hi := (smooth hρ hp α).continuous.integrable_of_hasCompactSupport hc (μ := volume)
  rw [← integral_add (reference_integrable hα h1 κ) (KernelInfinity.cos_integrable hi κ)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [correction, CauchyKernel.cutoff, div_one, hp 0 (by norm_num),
    GevreyBump.cutoff.plateau 0 (by norm_num)]
  ring

/-- Unit-scale high-frequency bound for every smooth even cutoff in §3.1.
No uniform derivative bounds across the class of cutoffs are needed. -/
theorem high_unit (hρ : ContDiff ℝ ∞ ρ) (he : ∀ x, ρ (-x) = ρ x)
    (hp : ∀ x, |x| ≤ 1/2 → ρ x = 1) (hs : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, κ ≠ 0 →
      |κ|^(N+1) * |(∫ r : ℝ, cos (κ*r) *
        CauchyKernel.cutoff ρ 1 α (HeatKernel.coefficient α) r 0)
        - FrozenKernel.G α |κ| 0| ≤ C := by
  obtain ⟨C,hC,hb⟩ := KernelTail.high_unit hα h1 N
  let M := ∫ r, ‖iteratedDeriv (N+1) (correction ρ α) r‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C+M, add_pos_of_pos_of_nonneg hC hM, fun κ hk => ?_⟩
  have hc := compact he (fun x hx => hs x (hx.trans (le_abs_self x))) α
  have hd := rapid (smooth hρ hp α) hc κ 0 (N+1)
  simp only [add_zero] at hd
  rw [change_cutoff hρ he hp hs hα h1 κ, add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (hb κ hk) hd

end Gsqg.KernelTailGeneral
