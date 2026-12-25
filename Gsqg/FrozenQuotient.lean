module

public import Gsqg.FrozenGround

@[expose] public section

/-!
# Endpoint quotient of the normalized bottom mode

Lemma (fr:D)(iii), pointwise part. We first define a continuous quotient
using the integral equation and its separated denominator. We then compare
the quotient at two points, averaging the comparison in the second point
with density φ². This avoids taking traces of general L² vectors.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.FrozenGround

namespace Gsqg.FrozenQuotient

variable (F : Front) (r : Regime) {d c C δ : ℝ}

def X (v : H F) (x : ℝ) := (row F (kernel F (physical r).G 1) v x).re

def denom (x : ℝ) := (U F (physical r)).value x - m F (physical r)

/-- The maximum keeps the extension defined off the branch. On E₊ the
true denominator is always used, including at the endpoints. -/
def Q (d : ℝ) (v : H F) (x : ℝ) := X F r v x / max (2*d*(1+r.B)) (denom F r x)

theorem continuous_Q (hd : 0 < d) (v : H F) : Continuous (Q F r d v) := by
  have hc := row_continuous_global F (physical r).G 1 v
  have hu := U_continuous_global F (physical r)
  have h₀ : 0 < 2*d*(1+r.B) := by have := r.hB; positivity
  exact (Complex.continuous_re.comp hc).div
    (continuous_const.max (hu.sub continuous_const))
      (fun _ => (h₀.trans_le (le_max_left _ _)).ne')

theorem X_nonnegative (v : H F) (hv : Nonnegative F v) {x : ℝ} (hx : x ∈ plus F) :
    0 ≤ X F r v x := by
  let A := kernel F (physical r).G 1
  change 0 ≤ RCLike.re (∫ y, A.M (x,y) * mulProfile F v y ∂μ F)
  rw [← integral_re (row_integrable F A v hx)]
  apply integral_nonneg_of_ae
  filter_upwards [hv, ae_pos F, ae_plus F] with y hy hp hym
  have h := plus_nonnegative F r x hx y hym
  change 0 ≤ (A.M (x,y)).re at h
  simpa [mulProfile, Complex.mul_re, Complex.mul_im, hy.2] using
    mul_nonneg h (mul_nonneg hp.2.le hy.1)

theorem X_osc (hb : Bounds F (physical r) d c C δ)
    (v : H F) (hn : ‖v‖ = 1) {x : ℝ} (hx : x ∈ plus F) :
    |X F r v x - X F r v 1| ≤ δ := by
  have hδ := F.small.1.trans_le hb.thin
  have he := row_oscillation F (kernel F (physical r).G 1) hx (one_mem F) hδ.le
    (fun y hy => by
      simp only [kernel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hb.oscillation x hx y hy) v
  rw [hn, mul_one] at he
  rw [X, X, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans he

variable (hb : Bounds F (physical r) d c C δ)
  (hm : m F (physical r) < 2*d*(1+r.B))

include hb hm

theorem denom_lower {x : ℝ} (hx : x ∈ plus F) : 2*d*(1+r.B) ≤ denom F r x := by
  have hu := U_lower F (physical r) hb x hx
  unfold denom
  change 4*d*(1+r.B) ≤ _ at hu
  linarith

theorem denom_pos {x : ℝ} (hx : x ∈ plus F) : 0 < denom F r x := by
  have hB := r.hB
  have hd := hb.hd
  exact (show 0 < 2*d*(1+r.B) by positivity).trans_le (denom_lower F r hb hm hx)

theorem Q_eq (v : H F) {x : ℝ} (hx : x ∈ plus F) :
    Q F r d v x * denom F r x = X F r v x := by
  rw [Q, max_eq_right (denom_lower F r hb hm hx),
    div_mul_cancel₀ _ (denom_pos F r hb hm hx).ne']

theorem Q_nonnegative (v : H F) (hv : Nonnegative F v) {x : ℝ} (hx : x ∈ plus F) :
    0 ≤ Q F r d v x := by
  rw [Q, max_eq_right (denom_lower F r hb hm hx)]
  exact div_nonneg (X_nonnegative F r v hv hx) (denom_pos F r hb hm hx).le

/-- The equation first gives the quotient on the interior up to a
null set. Continuity of Q supplies the boundary values independently of
the choice of representative for the input eigenvector. -/
theorem representative (v : H F) (hv : Nonnegative F v)
    (he : D F (physical r) v = (m F (physical r):ℂ) • v) :
    ∀ᵐ x ∂μ F, v x = ((F.φ x * Q F r d v x : ℝ) : ℂ) := by
  let V := U F (physical r)
  let A := kernel F (physical r).G 1
  change mult F V v - operator F A v = (m F (physical r) : ℂ) • v at he
  filter_upwards [mult_ae F V v, operator_ae F A v, hv, ae_plus F,
    Lp.coeFn_sub (mult F V v) (operator F A v), Lp.coeFn_smul (m F (physical r) : ℂ) v]
    with x hu ht hp hx hd hs
  rw [he, hs, Pi.sub_apply, hu, ht, Pi.smul_apply, smul_eq_mul] at hd
  have hreal := congrArg Complex.re hd
  simp only [mulProfile, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re] at hreal
  apply Complex.ext
  · rw [Complex.ofReal_re]
    apply mul_right_cancel₀ (denom_pos F r hb hm hx).ne'
    rw [mul_assoc, Q_eq F r hb hm v hx, denom]
    change _ * (V.value x - _) = F.φ x * (row F A v x).re
    linarith
  · exact hp.2

theorem average_Q (v : H F) (hv : Nonnegative F v)
    (he : D F (physical r) v = (m F (physical r):ℂ) • v) :
    average F (Q F r d v) = (⟪profile F, v⟫_ℂ).re := by
  rw [WeightedBlock.average, FrozenParam.overlap]
  apply integral_congr_ae
  filter_upwards [representative F r hb hm v hv he] with x hx
  simp only [mulProfile, hx, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The error has linear growth in the quotient at the second point,
whose average is already controlled by Hilbert space normalization. -/
theorem Q_compare (v : H F) (hn : ‖v‖ = 1) (hv : Nonnegative F v)
    {x y : ℝ} (hx : x ∈ plus F) (hy : y ∈ plus F) :
    |Q F r d v x - Q F r d v y| ≤ δ/d * (1 + Q F r d v y) := by
  have ha := X_osc F r hb v hn hx
  have h₁ := X_osc F r hb v hn hy
  have hx' : |X F r v x - X F r v y| ≤ 2*δ :=
    (abs_sub_le _ (X F r v 1) _).trans (by rw [abs_sub_comm _ (X F r v y)]; linarith)
  have hy' : |denom F r y - denom F r x| ≤ 2*δ*(1+r.B) := by
    rw [denom, denom, sub_sub_sub_cancel_right]
    have ha := U_oscillation F (physical r) hb y hy
    have hb' := U_oscillation F (physical r) hb x hx
    change _ ≤ δ*(1+r.B) at ha hb'
    refine (abs_sub_le _ ((U F (physical r)).value 1) _).trans ?_
    rw [abs_sub_comm _ ((U F (physical r)).value x)]
    linarith
  have hd := hb.hd
  have hδ := F.small.1.trans_le hb.thin
  have hy₀ := Q_nonnegative F r hb hm v hv hy
  have hB := r.hB
  have he : (Q F r d v x - Q F r d v y) * denom F r x =
      (X F r v x - X F r v y) + Q F r d v y * (denom F r y - denom F r x) := by
    rw [sub_mul, Q_eq F r hb hm v hx, mul_sub, Q_eq F r hb hm v hy]
    ring
  apply (mul_le_mul_iff_left₀ (denom_pos F r hb hm hx)).mp
  rw [← abs_of_pos (denom_pos F r hb hm hx), ← abs_mul, he, abs_of_pos (denom_pos F r hb hm hx)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hy₀]
  apply (add_le_add hx' (mul_le_mul_of_nonneg_left hy' hy₀)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (denom_lower F r hb hm hx)
    (show 0 ≤ δ/d * (1 + Q F r d v y) by positivity))
  field_simp
  nlinarith [mul_nonneg hδ.le hB]

theorem Q_near_average (v : H F) (hn : ‖v‖ = 1) (hv : Nonnegative F v)
    (he : D F (physical r) v = (m F (physical r):ℂ) • v) {x : ℝ} (hx : x ∈ plus F) :
    |Q F r d v x - (⟪profile F,v⟫_ℂ).re| ≤ 2*δ/d := by
  have hu : (⟪profile F,v⟫_ℂ).re ≤ 1 := by
    rw [profile_overlap F v hv]
    simpa [unit, hn] using norm_inner_le_norm (𝕜 := ℂ) (profile F) v
  have hd := hb.hd
  have hδ := F.small.1.trans_le hb.thin
  have hi : Integrable (fun y => Q F r d v y * F.φ y ^ 2) (μ F) :=
    ((continuous_Q F r hb.hd v).mul (F.smooth.continuous.pow 2)).integrableOn_Icc
  have ha : (∫ y, Q F r d v y * F.φ y ^ 2 ∂μ F) = (⟪profile F,v⟫_ℂ).re :=
    average_Q F r hb hm v hv he
  have hmass : (∫ y, F.φ y ^ 2 ∂μ F) = 1 := F.mass
  have hm' := phi_sq_integrable F
  have hid : Q F r d v x - (⟪profile F,v⟫_ℂ).re =
      ∫ y, Q F r d v x * F.φ y ^ 2 - Q F r d v y * F.φ y ^ 2 ∂μ F := by
    rw [integral_sub (hm'.const_mul _) hi, integral_const_mul, ha, hmass, mul_one]
  rw [hid, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hm'.add hi).const_mul (δ/d)) ?_).trans ?_
  · filter_upwards [ae_plus F] with y hy
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (F.φ y)), Pi.add_apply]
    apply (mul_le_mul_of_nonneg_right (Q_compare F r hb hm v hn hv hx hy) (sq_nonneg _)).trans_eq
    ring
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hm' hi, hmass, ha]
    calc
      _ ≤ δ/d * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

theorem Q_bound (v : H F) (hn : ‖v‖ = 1) (hv : Nonnegative F v)
    (he : D F (physical r) v = (m F (physical r):ℂ) • v) {x : ℝ} (hx : x ∈ plus F) :
    |Q F r d v x - 1| ≤ 4*δ/d := by
  refine (abs_sub_le _ (⟪profile F,v⟫_ℂ).re _).trans ?_
  exact (add_le_add (Q_near_average F r hb hm v hn hv he hx)
    (overlap_error F r hb hm v hn hv he)).trans_eq (by ring)

/-- The positive mode, including the quotient at both endpoints and
strict pointwise positivity of the continuous representative in the
interior. The cutoff 8 δ ≤ d is independent of frequency and shear. -/
theorem ground_quotient (hs : 8*δ ≤ d) :
    ∃ (v : H F) (q : ℝ → ℝ), ‖v‖ = 1 ∧ Nonnegative F v ∧
      1/2 ≤ (⟪profile F, v⟫_ℂ).re ∧
      D F (physical r) v = (m F (physical r) : ℂ) • v ∧
      Continuous q ∧ Continuous (fun x => F.φ x * q x) ∧
      (∀ᵐ x ∂μ F, v x = ((F.φ x * q x : ℝ) : ℂ)) ∧
      (∀ x ∈ plus F, |q x - 1| ≤ 4*δ/d ∧ 4*δ/d ≤ 1/2) ∧
      (∀ x ∈ Ioo (1-F.ε) (1+F.ε), 0 < F.φ x * q x) ∧
      Coercivity.Gap (D F (physical r)) (innerSL ℂ v) (3*d*(1+r.B)) := by
  obtain ⟨v, hn, hv, ho, he⟩ := ground F r hb hm hs
  have hc : 4*δ/d ≤ 1/2 := (div_le_iff₀ hb.hd).mpr (by linarith)
  have hq := continuous_Q F r hb.hd v
  have hm' : m F (physical r) < 3*d*(1+r.B) :=
    hm.trans (mul_lt_mul_of_pos_right (by linarith [hb.hd]) (by linarith [r.hB]))
  refine ⟨v, Q F r d v, hn, hv, ho, he, hq, F.smooth.continuous.mul hq,
    representative F r hb hm v hv he,
    (fun _ hx => ⟨Q_bound F r hb hm v hn hv he hx, hc⟩), ?_, ground_gap F r hb hm' v hn he⟩
  intro x hx
  have hp := Q_bound F r hb hm v hn hv he (show x ∈ plus F from ⟨hx.1.le, hx.2.le⟩)
  exact mul_pos (F.pos x hx) (by linarith [(abs_le.mp hp).1])

end Gsqg.FrozenQuotient
