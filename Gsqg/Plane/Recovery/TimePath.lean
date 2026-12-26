module

public import Gsqg.MovingFrame
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Short time estimates along a material path

On the nonconstant part of a transported scalar the velocity is bounded by a
multiple of the distance from the pole. On a sufficiently short interval the
distance stays comparable to its initial value. This allows us to estimate
the increment of the differentiated kernel by an integrable tail at one
endpoint. The bound on a long interval follows by bisection.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set MovingFrame

variable {s t α A B : ℝ} {y v : ℝ → Point}

private theorem path_radius (hst : s ≤ t) (hB : 0 ≤ B)
    (hshort : 2 * B * (t-s) ≤ 1)
    (hd : ∀ r ∈ Icc s t, HasDerivWithinAt y (v r) (Icc s t) r)
    (hv : ∀ r ∈ Icc s t, ‖v r‖ ≤ B * ‖y r‖)
    (r : ℝ) (hr : r ∈ Icc s t) :
    (1/2 : ℝ) * ‖y s‖ ≤ ‖y r‖ := by
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc s t).Nonempty from ⟨s, left_mem_Icc.mpr hst⟩)
    (HasDerivWithinAt.continuousOn hd).norm
  have hb (b : ℝ) (h : b ∈ Icc s t) : ‖v b‖ ≤ B * ‖y a‖ :=
    (hv b h).trans (mul_le_mul_of_nonneg_left (hmax h) hB)
  have hm := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hr ha
  have hh : ‖a-r‖ ≤ t-s := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [ha.1, ha.2, hr.1, hr.2]
  have he := hm.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hB (norm_nonneg _)))
  have hs : ‖y s‖ ≤ ‖y a‖ := hmax (left_mem_Icc.mpr hst)
  linarith only [he, hs, norm_sub_norm_le (y a) (y r),
    mul_le_mul_of_nonneg_right hshort (norm_nonneg (y a))]

/-- A pointwise bound with the power of the distance evaluated at the left endpoint. -/
theorem path_rate (ha : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g : Point → Mat}
    (hg : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z ∧
      ‖fderiv ℝ g z‖ ≤ A * ‖z‖ ^ (-3-α))
    (hst : s ≤ t) (hshort : 2 * B * (t-s) ≤ 1)
    (hd : ∀ r ∈ Icc s t, HasDerivWithinAt y (v r) (Icc s t) r)
    (hv : ∀ r ∈ Icc s t, ‖v r‖ ≤ B * ‖y r‖)
    (hz : ∀ r ∈ Icc s t, y r ≠ 0) :
    ‖g (-(y t)) - g (-(y s))‖ ≤
      (A * (1/2 : ℝ) ^ (-2-α) * B * (t-s)) * ‖y s‖ ^ (-2-α) := by
  have hs : 0 < ‖y s‖ := norm_pos_iff.mpr (hz s (left_mem_Icc.mpr hst))
  let d (r : ℝ) := fderiv ℝ g (-(y r)) (-(v r))
  have hdg (r : ℝ) (hr : r ∈ Icc s t) :
      HasDerivWithinAt (fun a => g (-(y a))) (d r) (Icc s t) r :=
    (hg _ (neg_ne_zero.mpr (hz r hr))).1.hasFDerivAt.comp_hasDerivWithinAt r (hd r hr).neg
  have hb (r : ℝ) (hr : r ∈ Icc s t) :
      ‖d r‖ ≤ A * B * (((1/2 : ℝ) * ‖y s‖) ^ (-2-α)) := by
    have hpow := (hg _ (neg_ne_zero.mpr (hz r hr))).2
    rw [norm_neg] at hpow
    have hpos : 0 < ‖y r‖ := norm_pos_iff.mpr (hz r hr)
    calc
      ‖d r‖ ≤ ‖fderiv ℝ g (-(y r))‖ * ‖-(v r)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (A * ‖y r‖ ^ (-3-α)) * (B * ‖y r‖) := by
        rw [norm_neg]
        exact mul_le_mul hpow (hv r hr) (norm_nonneg _) (by positivity)
      _ = A * B * ‖y r‖ ^ (-2-α) := by
        rw [show -2-α = (-3-α)+1 by ring, Real.rpow_add_one hpos.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (path_radius hst hB hshort hd hv r hr) (by linarith)) (mul_nonneg hA hB)
  have hm := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hdg hb
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hs.le] at hm
  exact hm.trans_eq (by ring)

/-- A uniform short-time rate on a closed interval extends to all pairs of times. -/
theorem global_rate {M : ℝ → Mat} {S D : ℝ}
    (h : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, s ≤ t → 2 * B * (t-s) ≤ 1 →
      ‖M t - M s‖ ≤ D * (t-s)) :
    ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S, ‖M t - M s‖ ≤ D * |t-s| := by
  have aux (n : ℕ) : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, s ≤ t →
      2 * B * (t-s) ≤ (n : ℝ) + 1 → ‖M t - M s‖ ≤ D * (t-s) := by
    induction n with
    | zero =>
      intro s hs t ht hst hn
      exact h s hs t ht hst (by simpa using hn)
    | succ n ih =>
      intro s hs t ht hst hn
      rw [Nat.cast_succ] at hn
      let m := (s+t)/2
      have hsm : s ≤ m := by dsimp [m]; linarith
      have hmt : m ≤ t := by dsimp [m]; linarith
      have hm : m ∈ Icc 0 S := ⟨hs.1.trans hsm, hmt.trans ht.2⟩
      have h₁ := ih s hs m hm hsm (by dsimp [m]; linarith only [hn, Nat.cast_nonneg (α := ℝ) n])
      have h₂ := ih m hm t ht hmt (by dsimp [m]; linarith only [hn, Nat.cast_nonneg (α := ℝ) n])
      rw [← sub_add_sub_cancel (M t) (M m) (M s)]
      exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
  have ho (s : ℝ) (hs : s ∈ Icc 0 S) (t : ℝ) (ht : t ∈ Icc 0 S) (hst : s ≤ t) :
      ‖M t - M s‖ ≤ D * |t-s| := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * B * (t-s))
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact aux n s hs t ht hst (by linarith)
  intro t ht s hs
  rcases le_total s t with hst | hts
  · exact ho s hs t ht hst
  · rw [norm_sub_rev, abs_sub_comm]
    exact ho t ht s hs hts

end Gsqg.Plane.Recovery.Time
