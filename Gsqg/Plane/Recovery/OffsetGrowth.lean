module

public import Gsqg.Recurrence

/-!
# Comparison along a lifted characteristic

The two smooth factors 1 ± Y allow the use of the ordinary chain rule.
The factor on the differentiated scalar matters only inside its support.
The velocity field need not be differentiated in this calculation.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Gsqg.Plane.Recovery.Offset

set_option maxHeartbeats 600000

variable {Y v e A b : ℝ → ℝ} {t D δ W Λ c γ : ℝ}

private theorem sign_bound {Y σ : ℝ} (hσ : |σ| ≤ 1) : |1+σ*Y| ≤ 1+|Y| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hσ)

private theorem product_bound {y σ v e A e' : ℝ}
    (hδ : 0 ≤ δ) (hw : 1 ≤ W) (hc : 0 ≤ c) (hl : 5*c*W ≤ Λ)
    (hσ : |σ| ≤ 1) (hy : |y| ≤ 2*D) (hv : |v| ≤ c + c*A)
    (he : |e| ≤ A) (hu : |e| ≤ 1)
    (hd : |e'| ≤ δ + W*(c*A)) (hs : 2 < |y| → |e'| ≤ δ) :
    |(0+σ*v)*e + (1+σ*y)*e'| ≤ (1+2*D)*δ + Λ*A := by
  have ha := (abs_nonneg _).trans he
  have hw₀ := zero_le_one.trans hw
  have h₁ : |(0+σ*v)*e| ≤ 2*c*A := by
    rw [zero_add,abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hσ).trans hv)
      (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left he hc,
      mul_le_mul_of_nonneg_left hu (mul_nonneg hc ha)]
  have h₂ : |(1+σ*y)*e'| ≤ (1+2*D)*δ + 3*W*(c*A) := by
    rw [abs_mul]
    have hf := (sign_bound (Y := y) hσ).trans (add_le_add le_rfl hy)
    by_cases h : 2 < |y|
    · exact (mul_le_mul hf (hs h) (abs_nonneg _) ((abs_nonneg _).trans hf)).trans
        (le_add_of_nonneg_right (by positivity))
    · refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
      rw [mul_add,mul_assoc 3]
      have hs' : |1 + σ*y| ≤ 3 := by linarith [sign_bound (Y := y) hσ]
      exact add_le_add (mul_le_mul_of_nonneg_right hf hδ)
        (mul_le_mul_of_nonneg_right hs' (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hl ha,
    mul_le_mul_of_nonneg_right hw (mul_nonneg hc ha)]

/-- Along the whole trajectory assume the previous barrier controls the
unweighted error. At the new endpoint this gives the weighted estimate. -/
theorem weighted_growth (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hw : 1 ≤ W) (hc : 0 ≤ c)
    (hl : 5*c*W ≤ Λ) (ha : Continuous A)
    (hy : ContinuousOn Y (Icc 0 t)) (he : ContinuousOn e (Icc 0 t))
    (dy : ∀ r ∈ Ioo 0 t, HasDerivAt Y (v r) r)
    (de : ∀ r ∈ Ioo 0 t, HasDerivAt e (deriv e r) r)
    (hY : ∀ r ∈ Icc 0 t, |Y r| ≤ 2*D)
    (hv : ∀ r ∈ Ioo 0 t, |v r| ≤ c + c*A r)
    (he₁ : ∀ r ∈ Ioo 0 t, |e r| ≤ A r)
    (he₂ : ∀ r ∈ Ioo 0 t, |e r| ≤ 1)
    (hd : ∀ r ∈ Ioo 0 t, |deriv e r| ≤ δ + W*(c*A r))
    (hs : ∀ r ∈ Ioo 0 t, 2 < |Y r| → |deriv e r| ≤ δ)
    (hzero : |e 0| ≤ δ) :
    (1+|Y t|)*|e t| ≤ (1+t) * ((1+2*D)*δ) + Λ * (∫ r in (0:ℝ)..t, A r) := by
  obtain ⟨σ,hσ,hσ'⟩ : ∃ σ : ℝ, |σ| ≤ 1 ∧ σ*Y t = |Y t| := by
    rcases le_total 0 (Y t) with h | h
    · exact ⟨1,by simp,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by simp [abs_of_nonpos h]⟩
  let f := fun r => (1+σ*Y r)*e r
  have hf : ContinuousOn f (Icc 0 t) :=
    (continuousOn_const.add (continuousOn_const.mul hy)).mul he
  have df (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt f (deriv f r) r ∧ |deriv f r| ≤ (1+2*D)*δ + Λ*A r := by
    have hd' : HasDerivAt f ((0+σ*v r)*e r + (1+σ*Y r)*deriv e r) r :=
      ((hasDerivAt_const r (1:ℝ)).add ((dy r hr).const_mul σ)).mul (de r hr)
    rw [hd'.deriv]
    exact ⟨hd',product_bound hδ hw hc hl hσ (hY r (Ioo_subset_Icc_self hr))
      (hv r hr) (he₁ r hr) (he₂ r hr) (hd r hr) (hs r hr)⟩
  have hi : IntervalIntegrable (deriv f) volume 0 t := by
    have hmain : Continuous (fun r => (1+2*D)*δ + Λ*A r) :=
      continuous_const.add (continuous_const.mul ha)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    have hmi : IntegrableOn (fun r => (1+2*D)*δ + Λ*A r) (Icc 0 t) :=
      hmain.continuousOn.integrableOn_Icc
    refine (hmi.mono_set Ioo_subset_Icc_self).mono' (measurable_deriv _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    exact (df _ hr).2
  have hz : |f 0| ≤ (1+2*D)*δ := by
    rw [show f 0 = (1+σ*Y 0)*e 0 from rfl,abs_mul]
    exact (mul_le_mul_of_nonneg_left hzero (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((sign_bound hσ).trans
        (add_le_add le_rfl (hY _ (left_mem_Icc.mpr ht)))) hδ)
  have h := Recurrence.segment_error ht hf (fun r hr => (df r hr).1) hi
    (ha.intervalIntegrable 0 t) (fun r hr => (df r hr).2)
  have hs' : |f t| = (1+|Y t|)*|e t| := by
    rw [show f t = (1+σ*Y t)*e t from rfl,hσ',abs_mul,abs_of_nonneg
      (show 0 ≤ 1+|Y t| by positivity)]
  rw [← hs']
  linarith only [h,hz]

/-- An escaping particle forces the barrier integral to reach one. -/
theorem escape_cost (ht : 0 ≤ t) (hγ : 0 < γ) (hc : 0 ≤ c) (hl : 2*c ≤ γ*Λ)
    (hy : ContinuousOn Y (Icc 0 t)) (dy : ∀ r ∈ Ioo 0 t, HasDerivAt Y (v r) r)
    (hi : IntervalIntegrable v volume 0 t)
    (hb : IntervalIntegrable b volume 0 t) (hb₀ : ∀ r ∈ Icc 0 t, 0 ≤ b r)
    (hbi : (∫ r in (0:ℝ)..t, b r) ≤ γ/2)
    (ha : Continuous A) (ha₀ : ∀ r ∈ Icc 0 t, 0 ≤ A r)
    (hv : ∀ r ∈ Icc 0 t, |Y r| ≤ 4*γ → |v r| ≤ b r + c*A r)
    (hy₀ : |Y 0| ≤ γ/2) (hyt : 3*γ/2 ≤ |Y t|) :
    1 ≤ Λ * (∫ r in (0:ℝ)..t, A r) := by
  have h := Recurrence.crossing_cost (b := γ) (r := 4*γ) ht hy dy hi hb
    ((ha.intervalIntegrable 0 t).const_mul c) hb₀
    (fun r hr => mul_nonneg hc (ha₀ r hr)) hv hy₀ (by linarith) (by linarith) (by linarith)
  rw [intervalIntegral.integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hγ
  linarith only [h,mul_le_mul_of_nonneg_right hl
    (intervalIntegral.integral_nonneg (μ := volume) ht ha₀)]

end Gsqg.Plane.Recovery.Offset
