module

public import Gsqg.Plane.Local.Gradient

/-!
# Divergence of powers of the gradient

On a finite time interval, a uniform bound for the integral of a larger
power gives bounds for the integrals of smaller nonnegative powers on
every regular subinterval. The additive term is the interval length and
accounts for times when the gradient supremum is below one.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Gsqg.Plane.Local

variable {p q S T : ℝ} {θ : ScalarPath}

/-- The right endpoint need not be a regular time. -/
theorem grad_integral_mono_power (hp : 0 ≤ p) (hpq : p ≤ q) (hT : 0 ≤ T)
    (hS : 0 ≤ S) (hst : S ≤ T) (hθ : ContinuousOn θ (Icc 0 S))
    (hB : (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) ≠ ⊤) :
    (∫ t in (0 : ℝ)..S, grad (θ t) ^ p) ≤
      T + (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q).toReal := by
  have hl : (∫⁻ t in Ico 0 S, Amplitude.gradSup (θ t) ^ p) ≤
      ∫⁻ t in Ico 0 T, (1 : ℝ≥0∞) + Amplitude.gradSup (θ t) ^ q := by
    refine (lintegral_mono_set (Ico_subset_Ico_right hst)).trans (lintegral_mono fun t => ?_)
    rcases le_total (Amplitude.gradSup (θ t)) 1 with ht | ht
    · exact (ENNReal.rpow_le_one ht hp).trans (le_add_of_nonneg_right zero_le)
    · exact (ENNReal.rpow_le_rpow_of_exponent_le ht hpq).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, Real.volume_Ico,
    sub_zero] at hl
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hB⟩) hl
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hB, ENNReal.toReal_ofReal hT,
    ← grad_integral hS hθ hp] at hb
  exact hb

theorem gradient_power_diverges (hp : 0 ≤ p) (hpq : p ≤ q) (hT : 0 < T)
    (hθ : ∀ S : ℝ, 0 < S → S < T → ContinuousOn θ (Icc 0 S))
    (hd : ∀ B : ℝ, ∃ S : ℝ, 0 < S ∧ S < T ∧ B < ∫ t in (0 : ℝ)..S, grad (θ t) ^ p) :
    (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) = ⊤ := by
  by_contra hB
  obtain ⟨S, hS, hst, h⟩ := hd (T + (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q).toReal)
  exact h.not_ge (grad_integral_mono_power hp hpq hT.le hS.le hst.le (hθ S hS hst) hB)

theorem gradient_diverges (hp : 0 ≤ p) (hp1 : p ≤ 1) (hT : 0 < T)
    (hθ : ∀ S : ℝ, 0 < S → S < T → ContinuousOn θ (Icc 0 S))
    (hd : ∀ B : ℝ, ∃ S : ℝ, 0 < S ∧ S < T ∧ B < ∫ t in (0 : ℝ)..S, grad (θ t) ^ p) :
    (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) = ⊤ := by
  simpa only [ENNReal.rpow_one] using gradient_power_diverges hp hp1 hT hθ hd

end Gsqg.Plane.Local
