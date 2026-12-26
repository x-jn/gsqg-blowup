module

public import Gsqg.Plane.Recovery.OffsetData
public import Gsqg.Plane.Recovery.FarDisplaced
public import Gsqg.StripSource

/-!
# Pointwise comparison after displacement

The near field is tested in the true coordinates. Outside the shifted mask,
a source point in the comparison window must have large vertical coordinate.
This permits the same weighted convolution bound for the correction at any
observation point, including the true center.
-/

@[expose] public section
noncomputable section
open Set

namespace Gsqg.Plane.Recovery.Offset

variable {k : Point → Point} {C H ν γ R ε d A : ℝ} {q p W : Field} {a z : Point}

theorem reference_estimate {U : Point → Point} {Z : Point}
    (hw : ∀ (x : Point) {f : Field} {B : ℝ}, 0 ≤ B →
      (∀ y, k (x-y) ≠ 0 → (1+|y.2|)*|f y| ≤ B) → ‖Kernel.convolve k f x‖ ≤ C*B)
    (hC : 1 ≤ C) (hH : 1 ≤ H) (hn : ν ∈ Icc (0:ℝ) (2*H))
    (hW : ∀ y, W y ∈ Icc (0:ℝ) 1) (hs : ∀ y : Point, 5/4 ≤ |y.2| → W y = 0)
    (hU : ‖U Z - ν • Kernel.convolve k W Z‖ ≤ 1) :
    ‖U Z‖ ≤ 16*C*H/2 := by
  have hval (y : Point) (_ : k (Z-y) ≠ 0) : (1+|y.2|)*|W y| ≤ 3 := by
    rcases le_total (5/4 : ℝ) |y.2| with hy | hy
    · rw [hs y hy, abs_zero, mul_zero]
      norm_num
    · rw [abs_of_nonneg (hW y).1]
      exact (mul_le_of_le_one_right (by positivity) (hW y).2).trans (by linarith)
  have h : ‖ν • Kernel.convolve k W Z‖ ≤ 2*H*(C*3) := by
    rw [norm_smul, Real.norm_of_nonneg hn.1]
    exact mul_le_mul hn.2 (hw Z (f := W) (by norm_num : (0:ℝ) ≤ 3) hval)
      (norm_nonneg _) (mul_nonneg zero_le_two (zero_le_one.trans hH))
  linarith only [hU, h, norm_sub_norm_le (U Z) (ν • Kernel.convolve k W Z),
    one_le_mul_of_one_le_of_one_le hC hH]

private theorem outside_weight {y : Point}
    (hγ : 0 < γ) (hR : 0 < R) (hε : 0 ≤ ε) (ha : ‖a‖ ≤ γ/16)
    (hp : ∀ y, p y ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A)
    (hy : ‖y+a‖ ≤ R/2) (hc : Comparison γ ε A q p W a y) :
    (1+|y.2|) * |ε * Far.Displaced.outside (StripSource.region γ R) a p y| ≤ A := by
  unfold Far.Displaced.outside
  by_cases h : y ∈ Far.shiftedMask (StripSource.region γ R) a
  · rw [indicator_of_notMem (show y ∉ (Far.shiftedMask (StripSource.region γ R) a)ᶜ
      from fun hm => hm h), mul_zero, abs_zero, mul_zero]
    exact hA
  · rw [indicator_of_mem (show y ∈ (Far.shiftedMask (StripSource.region γ R) a)ᶜ from h),
      abs_of_nonneg (mul_nonneg hε (hp y).1)]
    apply hc.2
    by_contra! hlt
    apply h
    change |(y+a).1| ≤ 2*R ∧ |(y+a).2| ≤ 2*γ
    have h₁ : |(y+a).1| ≤ R/2 := (norm_fst_le _).trans hy
    have h₂ : |a.2| ≤ γ/16 := (norm_snd_le _).trans ha
    refine ⟨h₁.trans (by linarith only [hR]), ?_⟩
    rw [Prod.snd_add]
    exact (abs_add_le _ _).trans (by linarith only [hlt, h₂, hγ])

theorem correction_estimate
    (hw : ∀ (x : Point) {f : Field} {B : ℝ}, 0 ≤ B →
      (∀ y, k (x-y) ≠ 0 → (1+|y.2|)*|f y| ≤ B) → ‖Kernel.convolve k f x‖ ≤ C*B)
    (hC : 1 ≤ C) (hH : 1 ≤ H) (hn : ν ∈ Icc (0:ℝ) (2*H))
    (hγ : 0 < γ) (hR : 0 < R) (hε : 0 ≤ ε) (ha : ‖a‖ ≤ γ/16)
    (hp : ∀ y, p y ∈ Icc (0:ℝ) 1) (hk : ∀ y, k y ≠ 0 → ‖y‖ ≤ d) (hA : 0 ≤ A)
    (hy : ∀ y : Point, ‖y-z‖ ≤ d → ‖y+a‖ ≤ R/2 ∧ Comparison γ ε A q p W a y) :
    ‖Far.Displaced.correction k ν ε a (StripSource.region γ R) q p W z‖ ≤ 16*C*H/2*A := by
  let f : Field := (q - fun y => W (y+a)) + ε • Far.Displaced.outside (StripSource.region γ R) a p
  have hb (y : Point) (h : k (z-y) ≠ 0) : (1+|y.2|)*|f y| ≤ 2*A := by
    obtain ⟨hm, hc⟩ := hy y ((norm_sub_rev y z).le.trans (hk _ h))
    have hfar := outside_weight hγ hR hε ha hp hA hm hc
    change (1+|y.2|) * |(q y-W (y+a))+ε * Far.Displaced.outside (StripSource.region γ R) a p y| ≤ 2*A
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 1+|y.2|)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add hc.1 hfar
  change ‖ν • Kernel.convolve k f z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hn.1]
  refine (mul_le_mul hn.2 (hw z (f := f) (by positivity : 0 ≤ 2*A) hb)
    (norm_nonneg _) (mul_nonneg zero_le_two (zero_le_one.trans hH))).trans ?_
  have hch := mul_nonneg (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hC hH)) hA
  linarith only [hch]

end Gsqg.Plane.Recovery.Offset
