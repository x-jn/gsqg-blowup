module

public import Gsqg.GevreyBump
public import Gsqg.CauchyKernel
public import Gsqg.KernelInfinity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# Oscillatory tail at zero height

For (nl:gdiff) it is enough to work at unit cutoff. The complementary
kernel is smooth across the origin, but not integrable at infinity. We
keep a finite upper endpoint during each integration by parts. Only the
last integral is estimated in absolute value.
-/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Gsqg.KernelTail

variable {α : ℝ}

/-- The complement of the actual cutoff, without the oscillatory phase. -/
def tail (α x : ℝ) : ℝ :=
  (1-GevreyBump.ρ x) * CauchyKernel.potential α (HeatKernel.coefficient α) x 0

theorem tail_zero (α : ℝ) : tail α =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [continuous_abs.continuousAt.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))] with x hx
  rw [tail, GevreyBump.cutoff.plateau _ hx.le, sub_self, zero_mul]

theorem smooth (α : ℝ) : ContDiff ℝ ∞ (tail α) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (tail_zero α)
  · unfold tail CauchyKernel.potential
    refine (contDiffAt_const.sub GevreyBump.cutoff.smooth.contDiffAt).mul
      (contDiffAt_const.mul ?_)
    exact ((contDiffAt_id.pow 2).add contDiffAt_const).rpow_const_of_ne
      (by simp [hx])

theorem zero_endpoint (α : ℝ) (j : ℕ) : iteratedDeriv j (tail α) 0 = 0 := by
  rw [(tail_zero α).iteratedDeriv_eq j]
  cases j <;> simp

/-- Every derivative agrees with an explicit power outside the cutoff. -/
theorem exterior (α : ℝ) (j : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 < x → iteratedDeriv j (tail α) x = C * x ^ (-(α+j)) := by
  induction j with
  | zero =>
    refine ⟨HeatKernel.coefficient α,fun x hx => ?_⟩
    have hp : 0 < x := zero_lt_one.trans hx
    rw [iteratedDeriv_zero, tail, GevreyBump.cutoff.support x (hx.le.trans (le_abs_self x)),
      sub_zero, one_mul, CauchyKernel.potential, zero_pow (by decide : 2 ≠ 0), add_zero,
      ← Real.rpow_natCast x 2, ← Real.rpow_mul hp.le]
    congr 2
    push_cast
    ring
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C * (-(α+j)), fun x hx => ?_⟩
    have hp : 0 < x := zero_lt_one.trans hx
    have he : iteratedDeriv j (tail α) =ᶠ[𝓝 x] fun t => C * t ^ (-(α+j)) :=
      (lt_mem_nhds hx).mono fun t ht => hC t ht
    rw [iteratedDeriv_succ, he.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := -(α+j)) (.inl hp.ne')).const_mul C).deriv]
    rw [← mul_assoc, Nat.cast_succ, show -(α+(j:ℝ))-1 = -(α+(j+1:ℝ)) by ring]

theorem vanishes (hα : 0 < α) (j : ℕ) :
    Tendsto (iteratedDeriv j (tail α)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := exterior α j
  have ht := (tendsto_rpow_neg_atTop (show 0 < α+j by positivity)).const_mul C
  rw [mul_zero] at ht
  exact ht.congr' ((eventually_gt_atTop 1).mono fun t ht' => (hC t ht').symm)

theorem integrable (hα : 0 < α) {j : ℕ} (hj : 0 < j) :
    IntegrableOn (iteratedDeriv j (tail α)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  refine ⟨((smooth α).continuous_iteratedDeriv j (by simp)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self, ?_⟩
  obtain ⟨C,hC⟩ := exterior α j
  have h : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hi := integrableOn_Ioi_rpow_of_lt (show -(α+j) < -1 by linarith) zero_lt_one
  exact (hi.const_mul C).congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hC x hx).symm)

/-- Clockwise phase shifts cycle through cos, sin, -cos, -sin. -/
def trunc (α κ θ : ℝ) (j : ℕ) (R : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..R, iteratedDeriv j (tail α) x * cos (κ*x+θ)

theorem parts (α κ θ : ℝ) (j : ℕ) (R : ℝ) :
    κ * trunc α κ θ j R =
      iteratedDeriv j (tail α) R * sin (κ*R+θ) - trunc α κ (θ-π/2) (j+1) R := by
  have hu := (smooth α).continuous_iteratedDeriv j (by simp)
  have hu' := (smooth α).continuous_iteratedDeriv (j+1) (by simp)
  have hd (x : ℝ) : HasDerivAt (iteratedDeriv j (tail α))
      (iteratedDeriv (j+1) (tail α) x) x := by
    rw [iteratedDeriv_succ]
    exact ((smooth α).differentiable_iteratedDeriv j (by simp) x).hasDerivAt
  have hv (x : ℝ) : HasDerivAt (fun t => sin (κ*t+θ)) (cos (κ*x+θ)*κ) x := by
    simpa using (((hasDerivAt_id' x).const_mul κ).add_const θ).sin
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := R) hu.continuousOn (v := fun x => sin (κ*x+θ)) (by fun_prop)
    (fun x _ => hd x) (fun x _ => hv x) (hu'.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [zero_endpoint, zero_mul, sub_zero, ← mul_assoc,
    intervalIntegral.integral_mul_const] at he
  rw [mul_comm, trunc, he, trunc]
  simp only [← add_sub_assoc, cos_sub_pi_div_two]

/-- Boundary factors tend to zero even at the first step, before the
undifferentiated tail has any integrable majorant. -/
theorem boundary (hα : 0 < α) (κ θ : ℝ) (j : ℕ) :
    Tendsto (fun R => iteratedDeriv j (tail α) R * sin (κ*R+θ)) atTop (𝓝 0) := by
  have hv := (vanishes hα j).norm
  rw [norm_zero] at hv
  refine squeeze_zero_norm (fun R => ?_) hv
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    rw [Real.norm_eq_abs]
    exact abs_sin_le_one _)

/-- The last step uses absolute convergence of the differentiated tail.
All preceding steps pass to limits of finite integration by parts. -/
theorem repeated_parts (hα : 0 < α) (κ θ : ℝ) (j n : ℕ) (hj : 0 < j+n) :
    ∃ L : ℝ, |L| ≤ (∫ x in Ioi 0, ‖iteratedDeriv (j+n) (tail α) x‖) ∧
      Tendsto (fun R => κ^n * trunc α κ θ j R) atTop (𝓝 L) := by
  induction n generalizing j θ with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul] at hj ⊢
    have hi := integrable hα hj
    have hcos : IntegrableOn (fun x => iteratedDeriv j (tail α) x * cos (κ*x+θ)) (Ioi 0) :=
      hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact abs_cos_le_one _)
    refine ⟨_,?_, intervalIntegral_tendsto_integral_Ioi 0 hcos tendsto_id⟩
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi.norm (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]
      exact abs_cos_le_one _)
  | succ n ih =>
    have hs : (j+1)+n = j+(n+1) := by omega
    obtain ⟨L,hL,ht⟩ := ih (θ-π/2) (j+1) (by omega)
    rw [hs] at hL
    refine ⟨-L, by rwa [abs_neg], ?_⟩
    have hb := ((boundary hα κ θ j).const_mul (κ^n)).sub ht
    rw [mul_zero, zero_sub] at hb
    refine hb.congr' (Eventually.of_forall fun R => ?_)
    dsimp only
    rw [pow_succ, mul_assoc, parts, mul_sub]

/-- Restore the two halves of the symmetric truncation. -/
theorem symmetric (α κ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in Icc (-R) R, tail α r * cos (κ*r)) = 2 * trunc α κ 0 0 R := by
  let f := fun r => tail α r * cos (κ*r)
  have hc : Continuous f := (smooth α).continuous.mul (by fun_prop)
  have he (r : ℝ) : f (-r) = f r := by
    simp only [f, tail, GevreyBump.even, CauchyKernel.potential, neg_sq, mul_neg, cos_neg]
  have ht := intervalIntegral.integral_comp_neg (a := 0) (b := R) f
  simp only [he,neg_zero] at ht
  change (∫ r in Icc (-R) R, f r) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hR),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) 0)
      (hc.intervalIntegrable 0 R), ← ht, two_mul]
  simp only [f,trunc,iteratedDeriv_zero, add_zero]

/-- At each sufficiently large endpoint the omitted tail is exactly
the symmetric full integral minus the compactly cut-off transform. -/
theorem subtraction (hα : 0 < α) (h1 : α < 1) (κ : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    2 * trunc α κ 0 0 R =
      (∫ r in Icc (-R) R, KernelInfinity.plane α 0 r * cos (|κ| * r)) -
      (∫ r : ℝ, cos (κ*r) * CauchyKernel.cutoff GevreyBump.ρ 1 α (HeatKernel.coefficient α) r 0) := by
  let F := fun r => KernelInfinity.plane α 0 r * cos (|κ| * r)
  let H := fun r => cos (κ*r) * CauchyKernel.cutoff GevreyBump.ρ 1 α (HeatKernel.coefficient α) r 0
  have hp : 0 ≤ R := zero_le_one.trans hR
  have hF : IntegrableOn F (Icc (-R) R) := KernelInfinity.truncated_integrable hα h1 hp 0 |κ|
  have hc (r : ℝ) : cos (|κ| * r) = cos (κ*r) := by
    rcases le_total 0 κ with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, cos_neg]
  have he (r : ℝ) : H r = F r * GevreyBump.ρ r := by
    simp only [H, F, hc, KernelInfinity.plane, KernelInfinity.coeff, CauchyKernel.cutoff,
      div_one, GevreyBump.cutoff.plateau 0 (by norm_num)]
    ring
  have hH : IntegrableOn H (Icc (-R) R) := by
    refine (hF.mul_bdd (c := 1) GevreyBump.measurable.aestronglyMeasurable
      (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact GevreyBump.abs_le _)).congr
        (ae_of_all _ fun r => (he r).symm)
  have hz : ∀ r ∉ Icc (-R) R, H r = 0 := by
    intro r hr
    have hrr : 1 ≤ |r| := hR.trans (le_of_not_ge fun h => hr (abs_le.mp h))
    rw [he, GevreyBump.cutoff.support _ hrr, mul_zero]
  change _ = (∫ r in Icc (-R) R, F r) - ∫ r, H r
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← integral_sub hF hH, ← symmetric α κ hp]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [he]
  simp only [F, hc, KernelInfinity.plane, KernelInfinity.coeff, tail]
  ring

/-- Unit-scale form of (nl:gdiff). The constant is independent of κ
and involves just the L¹ norm of the derivative of order N+1. -/
theorem high_unit (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, κ ≠ 0 →
      |κ|^(N+1) * |(∫ r : ℝ, cos (κ*r) *
        CauchyKernel.cutoff GevreyBump.ρ 1 α (HeatKernel.coefficient α) r 0)
        - FrozenKernel.G α |κ| 0| ≤ C := by
  let M := ∫ x in Ioi (0:ℝ), ‖iteratedDeriv (N+1) (tail α) x‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨2*M+1, by positivity, fun κ hk => ?_⟩
  obtain ⟨L,hL,ht⟩ := repeated_parts hα κ 0 0 (N+1) (by omega)
  rw [Nat.zero_add] at hL
  let B := ∫ r : ℝ, cos (κ*r) * CauchyKernel.cutoff GevreyBump.ρ 1 α (HeatKernel.coefficient α) r 0
  have hb := ((KernelInfinity.horizontal_limit hα h1 hk 0).sub_const B).const_mul (κ^(N+1))
  have he : κ^(N+1) * (FrozenKernel.G α |κ| 0 - B) = 2*L := by
    apply tendsto_nhds_unique hb
    refine (ht.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    rw [mul_left_comm, subtraction hα h1 κ hR]
  change |κ|^(N+1) * |B - FrozenKernel.G α |κ| 0| ≤ _
  rw [abs_sub_comm, ← abs_pow, ← abs_mul, he, abs_mul, abs_of_pos zero_lt_two]
  exact (mul_le_mul_of_nonneg_left hL zero_le_two).trans (le_add_of_nonneg_right zero_le_one)

end Gsqg.KernelTail
