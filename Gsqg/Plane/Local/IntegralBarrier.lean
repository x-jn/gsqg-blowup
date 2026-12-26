module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-!
# A lower blowup rate from an integrated growth estimate

If a nonnegative function satisfies a Grönwall bound with its own
integral in the exponent, then divergence of that integral forces a
pointwise lower bound. No derivative of the function itself is used.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Gsqg.Plane.Local

variable {s S T D A : ℝ} {g : ℝ → ℝ}

/-- Apply the mean value theorem to the exponential of the negative
primitive. -/
theorem exp_barrier (hs : s ≤ S) (hg : ContinuousOn g (Icc s S)) (hD : 0 ≤ D)
    (hB : ∀ t ∈ Ioo s S, g t ≤ A * Real.exp (D * ∫ x in s..t, g x)) :
    1 - D * A * (S - s) ≤ Real.exp (-(D * ∫ x in s..S, g x)) := by
  let G := fun t => ∫ x in s..t, g x
  have hc : ContinuousOn G (Icc s S) := by
    have hi : IntegrableOn g (uIcc s S) := by
      rw [uIcc_of_le hs]
      exact hg.integrableOn_Icc
    simpa only [G, uIcc_of_le hs] using intervalIntegral.continuousOn_primitive_interval hi
  have hd (t : ℝ) (ht : t ∈ Ioo s S) : HasDerivAt G (g t) t := by
    have h' := hg.mono (Ioo_subset_Icc_self (a := s) (b := S))
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (h'.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
  let F := fun t => Real.exp (-(D * G t)) + D * A * t
  have hF (t : ℝ) (ht : t ∈ interior (Icc s S)) :
      ∃ d, HasDerivAt F d t ∧ 0 ≤ d := by
    rw [interior_Icc] at ht
    refine ⟨_, ((hd t ht).const_mul D).neg.exp.add ((hasDerivAt_id' t).const_mul (D*A)), ?_⟩
    have he : g t * Real.exp (-(D * G t)) ≤ A := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hB _ ht
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_left he hD]
  have hm : MonotoneOn F (Icc s S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      ((Real.continuous_exp.comp_continuousOn (hc.const_mul D).neg).add
        (continuousOn_id.const_mul (D*A)))
    · intro t ht
      obtain ⟨_, h, _⟩ := hF t ht
      exact h.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, h, hn⟩ := hF t ht
      exact hn.trans_eq h.deriv.symm
  have he := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simp only [F,G,intervalIntegral.integral_same,mul_zero,neg_zero,Real.exp_zero] at he
  linarith only [he]

/-- On any interval where the denominator is positive, the same
barrier gives a pointwise upper bound. -/
theorem growth_upper (hs : s < S) (hST : S ≤ T)
    (hg : ContinuousOn g (Icc s S)) (hg₀ : 0 ≤ g S)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hsmall : D * A * (T - s) < 1)
    (hB : ∀ t ∈ Ioc s S, g t ≤ A * Real.exp (D * ∫ x in s..t, g x)) :
    g S ≤ A / (1 - D * A * (T - s)) := by
  have he := exp_barrier hs.le hg hD (fun t ht => hB t (Ioo_subset_Ioc_self ht))
  rw [le_div_iff₀ (sub_pos.mpr hsmall)]
  refine (mul_le_mul_of_nonneg_left ((sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub hST le_rfl) (mul_nonneg hD hA))).trans he) hg₀).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hB S (right_mem_Ioc.mpr hs)

/-- The lower bound is valid even when the nonnegative coefficient
is zero. In that case the hypotheses imply a contradiction. -/
theorem integrated_growth_rate (hs : 0 ≤ s) (hst : s < T)
    (hg : ∀ S, 0 < S → S < T → ContinuousOn g (Icc 0 S))
    (hg₀ : ∀ t, 0 ≤ g t) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hB : ∀ t ∈ Ioo s T, g t ≤ A * Real.exp (D * ∫ x in s..t, g x))
    (hd : ∀ B : ℝ, ∃ S : ℝ, 0 < S ∧ S < T ∧ B < ∫ x in (0:ℝ)..S, g x) :
    1 ≤ D * A * (T - s) := by
  by_contra! hsmall
  let C := A / (1 - D * A * (T - s))
  have hC : 0 ≤ C := div_nonneg hA (sub_pos.mpr hsmall).le
  obtain ⟨S,hS,hST,hI⟩ := hd ((∫ x in (0:ℝ)..s, g x) + (T - s) * C)
  have hψ := hg S hS hST
  have hi : IntervalIntegrable g volume 0 s :=
    ((hg (max s S) (hS.trans_le (le_max_right ..)) (max_lt hst hST)).mono
      (Icc_subset_Icc_right (le_max_left ..))).intervalIntegrable_of_Icc hs
  apply hI.not_ge
  rcases le_total S s with hSs | hSs
  · exact (intervalIntegral.integral_mono_interval le_rfl hS.le hSs
      (Filter.Eventually.of_forall hg₀) hi).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst.le) hC))
  have hj : IntervalIntegrable g volume s S :=
    (hψ.mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc hSs
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  refine add_le_add le_rfl ?_
  have hu (t : ℝ) (ht : t ∈ Ioo s S) : g t ≤ C :=
    growth_upper ht.1 (ht.2.trans hST).le
      (hψ.mono (Icc_subset_Icc hs ht.2.le)) (hg₀ _) hD hA hsmall
      (fun x hx => hB x ⟨hx.1, hx.2.trans_lt (ht.2.trans hST)⟩)
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hSs hj
    (intervalIntegrable_const (c := C)) hu).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_sub hST.le le_rfl) hC

end Gsqg.Plane.Local
