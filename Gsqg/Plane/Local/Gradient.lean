module

public import Gsqg.Plane.Amplitude
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The gradient supremum and its time integral on the plane

The unweighted first Schwartz seminorm is the supremum of the Euclidean
operator norm of the differential. This description gives continuity
along Schwartz paths without choosing maximizing points. We compare the
real integral on a regular interval with the extended integral on a
possibly longer interval.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace Gsqg.Plane.Local

def grad (f : Data) : ℝ := SchwartzMap.seminorm ℝ 0 1 f

theorem grad_nonneg (f : Data) : 0 ≤ grad f :=
  (norm_nonneg _).trans (SchwartzMap.norm_fderiv_le_seminorm ℝ f 0)

theorem norm_fderiv_le_grad (f : Data) (x : E) : ‖fderiv ℝ f x‖ ≤ grad f :=
  SchwartzMap.norm_fderiv_le_seminorm ℝ f x

theorem grad_le {f : Data} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    grad f ≤ M := by
  refine SchwartzMap.seminorm_le_bound ℝ 0 1 f hM fun x => ?_
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using h x

theorem continuous_grad : Continuous grad :=
  SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 1

theorem gradSup_eq (f : Data) : Amplitude.gradSup f = ENNReal.ofReal (grad f) := by
  have hu : Amplitude.gradSup f ≤ ENNReal.ofReal (grad f) :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (norm_fderiv_le_grad f x)
  have hf : Amplitude.gradSup f ≠ ⊤ := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm hu ((ENNReal.ofReal_le_iff_le_toReal hf).mpr
    (grad_le ENNReal.toReal_nonneg fun x => ?_))
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup (fun y : E => ENNReal.ofReal ‖fderiv ℝ f y‖) x)

theorem gradSup_ne_top (f : Data) : Amplitude.gradSup f ≠ ⊤ := by
  rw [gradSup_eq]
  exact ENNReal.ofReal_ne_top

theorem gradSup_toReal (f : Data) : (Amplitude.gradSup f).toReal = grad f := by
  rw [gradSup_eq, ENNReal.toReal_ofReal (grad_nonneg f)]

variable {S T p : ℝ} {θ : ScalarPath}

theorem gradSup_rpow_eq (f : Data) (hp : 0 ≤ p) :
    Amplitude.gradSup f ^ p = ENNReal.ofReal (grad f ^ p) := by
  rw [gradSup_eq, ENNReal.ofReal_rpow_of_nonneg (grad_nonneg f) hp]


theorem continuousOn_grad_rpow (hθ : ContinuousOn θ (Icc 0 S)) (hp : 0 ≤ p) :
    ContinuousOn (fun t => grad (θ t) ^ p) (Icc 0 S) :=
  (continuous_grad.comp_continuousOn hθ).rpow_const (fun _ _ => .inr hp)

/-- The equality in extended nonnegative reals also guarantees finiteness
of the integral on every compact regular interval. -/
theorem ofReal_grad_integral (hS : 0 ≤ S) (hθ : ContinuousOn θ (Icc 0 S)) (hp : 0 ≤ p) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..S, grad (θ t) ^ p) =
      ∫⁻ t in Ico 0 S, Amplitude.gradSup (θ t) ^ p := by
  rw [intervalIntegral.integral_of_le hS, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ico]
  simp_rw [gradSup_rpow_eq _ hp]
  exact ofReal_integral_eq_lintegral_ofReal
    ((continuousOn_grad_rpow hθ hp).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (Eventually.of_forall fun t => Real.rpow_nonneg (grad_nonneg (θ t)) p)

theorem grad_integral_ne_top (hS : 0 ≤ S) (hθ : ContinuousOn θ (Icc 0 S)) (hp : 0 ≤ p) :
    (∫⁻ t in Ico 0 S, Amplitude.gradSup (θ t) ^ p) ≠ ⊤ := by
  rw [← ofReal_grad_integral hS hθ hp]
  exact ENNReal.ofReal_ne_top

theorem grad_integral (hS : 0 ≤ S) (hθ : ContinuousOn θ (Icc 0 S)) (hp : 0 ≤ p) :
    (∫ t in (0 : ℝ)..S, grad (θ t) ^ p) =
      (∫⁻ t in Ico 0 S, Amplitude.gradSup (θ t) ^ p).toReal := by
  rw [← ofReal_grad_integral hS hθ hp, ENNReal.toReal_ofReal]
  rw [intervalIntegral.integral_of_le hS]
  exact integral_nonneg fun t => Real.rpow_nonneg (grad_nonneg (θ t)) p

/-- The larger interval may run up to a maximal lifetime. Only the scalar
on the shorter closed interval must be continuous in Schwartz space. -/
theorem grad_integral_mono (hS : 0 ≤ S) (hθ : ContinuousOn θ (Icc 0 S)) (hp : 0 ≤ p)
    (hst : S ≤ T) (hB : (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ p) ≠ ⊤) :
    (∫ t in (0 : ℝ)..S, grad (θ t) ^ p) ≤
      (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ p).toReal := by
  rw [grad_integral hS hθ hp]
  exact ENNReal.toReal_mono hB (lintegral_mono_set (Ico_subset_Ico_right hst))

end Gsqg.Plane.Local
