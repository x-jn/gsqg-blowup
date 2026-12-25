module

public import Gsqg.Spec
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smooth periodic cutoffs for the nonempty factors in ou:X(i)

Use a fixed smooth even bump on the line, applied to the signed chord length
divided by the width. Translation through one period changes the sign of
the chord. The margin between the outer radius 9/10 and 1 compensates for
the difference between arc length and chord length for widths at most 1.
The derivative bounds hold on the entire plane, uniformly in the width.
-/

noncomputable section
open Real Set
open scoped ContDiff
namespace Gsqg.Cutoff

variable {w t : ℝ}

/-- The profile stays fixed as the strip index varies. -/
def profile : ContDiffBump (0 : ℝ) := ⟨3 / 4, 9 / 10, by norm_num, by norm_num⟩

def bump (w t : ℝ) : ℝ := profile ((2 / w) * sin (t / 2))

theorem smooth (_hw : 0 < w) (_hw' : w ≤ 1) : ContDiff ℝ ∞ (bump w) :=
  profile.contDiff.comp (contDiff_const.mul (contDiff_id.div_const 2).sin)

theorem even (_hw : 0 < w) (_hw' : w ≤ 1) (t : ℝ) : bump w (-t) = bump w t := by
  simp only [bump, neg_div, sin_neg, mul_neg, profile.neg]

theorem periodic (_hw : 0 < w) (_hw' : w ≤ 1) (t : ℝ) (k : ℤ) :
    bump w (t + 2 * Real.pi * k) = bump w t := by
  have h : Function.Periodic (bump w) (2 * π) := by
    intro s
    simp only [bump, show (s + 2 * π) / 2 = s / 2 + π by ring, sin_add_pi, mul_neg,
      profile.neg]
  rw [mul_comm (2 * π) (k : ℝ)]
  exact h.int_mul k t

theorem range (_hw : 0 < w) (_hw' : w ≤ 1) (t : ℝ) : bump w t ∈ Icc (0 : ℝ) 1 :=
  ⟨profile.nonneg, profile.le_one⟩

theorem one (hw : 0 < w) (_hw' : w ≤ 1) (ht : |t| ≤ 3 / 4 * w) : bump w t = 1 := by
  apply profile.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < (2 / w))]
  change (2 / w) * |sin (t / 2)| ≤ 3 / 4
  rw [div_mul_eq_mul_div, div_le_iff₀ hw]
  refine le_trans ?_ ht
  calc
    _ ≤ 2 * |t / 2| := mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num)
    _ = |t| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- On the central cell, chords at angular distances at least w from the
origin are long enough to reach the zero region of the fixed profile. -/
theorem chord_lower (hw : 0 < w) (hw' : w ≤ 1) (h : w ≤ |t|) (ht : |t| ≤ π) :
    (9 / 10 : ℝ) * w ≤ 2 * |sin (t / 2)| := by
  have h3 : w ^ 3 ≤ w := by
    simpa only [pow_one] using pow_le_pow_of_le_one hw.le hw' (by norm_num : 1 ≤ (3 : ℕ))
  have hl := sin_ge_sub_cube (half_pos hw).le
  have hm := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_neg_of_pos pi_div_two_pos).le.trans (half_pos hw).le)
    (show |t| / 2 ≤ π / 2 by linarith) (show w / 2 ≤ |t| / 2 by linarith)
  have hu : sin (|t| / 2) ≤ |sin (t / 2)| := by
    rcases le_total 0 t with ht' | ht'
    · rw [abs_of_nonneg ht']
      exact le_abs_self _
    · rw [abs_of_nonpos ht', neg_div, sin_neg]
      exact neg_le_abs _
  linarith

theorem zero (hw : 0 < w) (hw' : w ≤ 1) (h : w ≤ |t|) (ht : |t| ≤ π) :
    bump w t = 0 := by
  apply profile.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / w),
    div_mul_eq_mul_div, le_div_iff₀ hw]
  exact chord_lower hw hw' h ht

public theorem profile_bounds (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i profile y‖ ≤ C :=
  profile.hasCompactSupport.exists_bound_iteratedFDeriv profile.contDiff k

/-- A common bound at a given order, independent of position and width. -/
def bound (k : ℕ) : ℝ := k.factorial * (profile_bounds k).choose * 2 ^ k

theorem bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  have h := (profile_bounds k).choose_spec.1
  unfold bound
  positivity

private theorem sin_linear (L : Point →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (i : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ i (sin ∘ L) z‖ ≤ 1 := by
  rw [L.iteratedFDeriv_comp_right (n := ∞) contDiff_sin z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_iteratedDeriv_sin_le_one _ _)
  simpa using (show ‖L‖ ^ i ≤ 1 from pow_le_one₀ (norm_nonneg L) hL)

private theorem lifted (hw : 0 < w) (hw' : w ≤ 1) (L : Point →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1) (k : ℕ) (z : Point) :
    w ^ k * ‖iteratedFDeriv ℝ k (fun x => bump w (L x)) z‖ ≤ bound k := by
  let P : Point →L[ℝ] ℝ := (2 : ℝ)⁻¹ • L
  have hP : ‖P‖ ≤ 1 := by
    unfold P
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hL).trans (by norm_num)
  let u := (2 / w) • (sin ∘ P)
  have hu : ContDiff ℝ ∞ (sin ∘ P) := contDiff_sin.comp P.contDiff
  have hb : (fun x => bump w (L x)) = profile ∘ u := by
    funext x
    change profile (2 / w * sin (L x / 2)) = profile (2 / w * sin ((2 : ℝ)⁻¹ * L x))
    rw [div_eq_inv_mul (L x) 2]
  rw [hb]
  have hin (i : ℕ) (hi : 1 ≤ i) (_hik : i ≤ k) :
      ‖iteratedFDeriv ℝ i u z‖ ≤ (2 / w) ^ i := by
    have hc : ContDiffAt ℝ i (sin ∘ P) z := (hu.of_le (by simp)).contDiffAt
    have h2 : 1 ≤ 2 / w := (one_le_div hw).mpr (hw'.trans one_le_two)
    unfold u
    rw [iteratedFDeriv_const_smul_apply hc, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans h2)]
    exact (mul_le_of_le_one_right (zero_le_one.trans h2) (sin_linear P hP i z)).trans
      (le_self_pow₀ h2 (Nat.ne_of_gt hi))
  have he := norm_iteratedFDeriv_comp_le (n := k) (N := ∞) profile.contDiff
    (hu.const_smul (2 / w)) (by simp) z
    (fun i hi => (profile_bounds k).choose_spec.2 i hi (u z)) hin
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hw.le k)).trans
  unfold bound
  rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hw.ne']

theorem deriv_fst (hw : 0 < w) (hw' : w ≤ 1) (k : ℕ) (z : Point) :
    w ^ k * ‖iteratedFDeriv ℝ k (fun x : Point => bump w x.1) z‖ ≤ bound k :=
  lifted hw hw' (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..) k z

theorem deriv_snd (hw : 0 < w) (hw' : w ≤ 1) (k : ℕ) (z : Point) :
    w ^ k * ‖iteratedFDeriv ℝ k (fun x : Point => bump w x.2) z‖ ≤ bound k :=
  lifted hw hw' (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..) k z

end Gsqg.Cutoff
