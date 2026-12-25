module

public import Gsqg.GraphFront
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section

/-!
# One derivative of gain on a frozen front

In (fr:gain), the source is only Cⁿ with compact support. We first integrate
the formal derivative on a finite interval. Fubini and the fundamental
theorem on the two sides of the diagonal give the derivative formula.
All remaining derivatives fall on the source.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace Gsqg.FrontGain

open FrozenKernel

variable {α k : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- The singularity of the physical derivative is locally integrable,
including at zero frequency. -/
theorem slope_local (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k) :
    LocallyIntegrable (deriv (G α k)) volume := by
  refine locallyIntegrable_of_norm_le_rpow (α := α) (C := (1-α) * C α)
    (by simp) (by simpa using h1) ?_ (measurable_deriv _).aestronglyMeasurable
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  simpa only [Real.norm_eq_abs] using (GraphFront.slope_both hα h1 hk hx).2

/-- An interval crossing the diagonal is handled by cancellation of
the two endpoint values at zero. -/
theorem slope_integral (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k) (a b : ℝ) :
    (∫ x in a..b, deriv (G α k) x) = G α k b - G α k a := by
  have hI (u v : ℝ) : IntervalIntegrable (deriv (G α k)) volume u v :=
    intervalIntegrable_iff.mpr
      (((slope_local hα h1 hk).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have h₀ (v : ℝ) : (∫ x in (0:ℝ)..v, deriv (G α k) x) = G α k v - G α k 0 := by
    rcases le_total 0 v with hv|hv
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv
        (G_continuous hα h1 hk).continuousOn
        (fun x hx => (GraphFront.slope_both hα h1 hk hx.1.ne').1) (hI _ _)
    · rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv
          (G_continuous hα h1 hk).continuousOn
          (fun x hx => (GraphFront.slope_both hα h1 hk hx.2.ne).1) (hI _ _), neg_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI a 0) (hI 0 b),
    intervalIntegral.integral_symm, h₀ a, h₀ b]
  ring

/-- With the source compactly supported, absolute integrability on a
bounded output interval follows from continuity of the convolution of
the two absolute values. -/
theorem slope_joint (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k)
    (hf : Continuous f) (hs : HasCompactSupport f) (a b : ℝ) :
    Integrable (Function.uncurry (fun x y => deriv (G α k) (x-y) * f y))
      ((volume.restrict (uIoc a b)).prod volume) := by
  have hi := slope_local hα h1 hk
  have hm : Measurable (Function.uncurry (fun x y => deriv (G α k) (x-y) * f y)) :=
    ((measurable_deriv _).comp (measurable_fst.sub measurable_snd)).mul
      (hf.measurable.comp measurable_snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨.of_forall (fun x => hs.convolutionExists_left
    (ContinuousLinearMap.mul ℝ ℝ).flip hf hi x), ?_⟩
  have hnorm : LocallyIntegrable (fun x => ‖deriv (G α k) x‖) volume := by
    rw [locallyIntegrable_iff]
    exact fun _ h => (hi.integrableOn_isCompact h).norm
  have hc := hs.norm.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ).flip hf.norm hnorm
  simp only [Function.uncurry, norm_mul]
  exact intervalIntegrable_iff.mp (hc.intervalIntegrable a b)

theorem convolution_increment (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k)
    (hf : Continuous f) (hs : HasCompactSupport f) (a b : ℝ) :
    (∫ x in a..b, ∫ y, deriv (G α k) (x-y) * f y) =
      (∫ y, G α k (b-y) * f y) - ∫ y, G α k (a-y) * f y := by
  have hi (x : ℝ) : Integrable (fun y => G α k (x-y) * f y) :=
    hs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ).flip hf
      (G_continuous hα h1 hk).locallyIntegrable x
  rw [intervalIntegral_integral_swap (slope_joint hα h1 hk hf hs a b), ← integral_sub (hi b) (hi a)]
  apply integral_congr_ae
  filter_upwards with y
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right,
    slope_integral hα h1 hk, sub_mul]

theorem convolution_derivative (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k)
    (hf : Continuous f) (hs : HasCompactSupport f) (x : ℝ) :
    HasDerivAt (fun z => ∫ y, G α k (z-y) * f y)
      (∫ y, deriv (G α k) (x-y) * f y) x := by
  have hc : Continuous (fun z => ∫ y, deriv (G α k) (z-y) * f y) :=
    hs.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ).flip hf (slope_local hα h1 hk)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const
      (∫ y, G α k (0-y) * f y)
  simpa only [convolution_increment hα h1 hk hf hs, sub_add_cancel] using hd

/-- Regularity gain in (fr:gain), also valid for the renormalized zero mode. -/
theorem gain (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k)
    (hf : ContDiff ℝ n f) (hs : HasCompactSupport f) :
    ContDiff ℝ (n+1 : ℕ) (fun x => ∫ y, G α k (x-y) * f y) := by
  have hd := convolution_derivative hα h1 hk hf.continuous hs
  rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun x => ∫ y, G α k (x-y) * f y) =
      fun x => ∫ y, deriv (G α k) (x-y) * f y from funext fun x => (hd x).deriv]
  exact hs.contDiff_convolution_left (n := n) (ContinuousLinearMap.mul ℝ ℝ).flip hf
    (slope_local hα h1 hk)

end Gsqg.FrontGain
