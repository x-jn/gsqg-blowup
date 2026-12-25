module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Iteration of the vertical-spreading estimate

Lemma 6.19 (`ou:spread`). The first step gives the shell estimates.
The second step iterates `ou:rec` to obtain `ou:Y`.
-/

noncomputable section

open Real

namespace Gsqg.Spread

variable {α : ℝ}

/-- Item 9 in §6. The ceiling formula realizes the minimum over natural numbers. -/
def count (α : ℝ) := ⌈log (4 / α) / (-log (1 - α))⌉₊

theorem count_le_iff (ha : 0 < α) (ha' : α < 1) (n : ℕ) :
    count α ≤ n ↔ (1 - α) ^ n ≤ α / 4 := by
  have hp : 0 < 1 - α := sub_pos.mpr ha'
  have hl : 0 < -log (1 - α) := neg_pos.mpr (log_neg hp (by linarith))
  rw [count, Nat.ceil_le, div_le_iff₀ hl, log_div (by norm_num) ha.ne',
    ← log_le_log_iff (pow_pos hp _) (by positivity), log_pow, log_div ha.ne' (by norm_num)]
  constructor <;> intro h <;> linarith

theorem count_spec (ha : 0 < α) (ha' : α < 1) :
    (1 - α) ^ count α ≤ α / 4 :=
  (count_le_iff ha ha' _).mp le_rfl

/-- Explicit bounds for the asymptotic order given in item 9. -/
theorem count_bounds (ha : 0 < α) (ha' : α < 1) :
    (1 - α) * log (4/α) / α ≤ count α ∧
    (count α : ℝ) < log (4/α) / α + 1 := by
  have hp := sub_pos.mpr ha'
  have hal : α ≤ -log (1 - α) := by linarith [log_le_sub_one_of_pos hp]
  have hp' := ha.trans_le hal
  have hlog : 0 < log (4 / α) := log_pos (by rw [lt_div_iff₀ ha]; linarith)
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hu
  have hu' : (1 - α) * (-log (1 - α)) ≤ α := by
    have hm := mul_le_mul_of_nonneg_left hu hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hm
    linarith
  unfold count
  constructor
  · refine le_trans ?_ (Nat.le_ceil _)
    rw [div_le_div_iff₀ ha hp']
    nlinarith only [mul_le_mul_of_nonneg_left hu' hlog.le]
  · refine lt_of_lt_of_le (Nat.ceil_lt_add_one (div_nonneg hlog.le hp'.le)) ?_
    exact add_le_add_left (div_le_div_of_nonneg_left hlog.le ha hal) _

/-- The two terms on the right of `ou:Yn`, with E = ρmax^(-α). -/
def profile (r y E : ℝ) := r ^ y + r * E

variable {r y E P Q : ℝ}

theorem profile_ge_one (hr : 1 ≤ r) (hy : 0 ≤ y) (hE : 0 ≤ E) :
    1 ≤ profile r y E :=
  (Real.one_le_rpow hr hy).trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hr) hE))

theorem profile_dilate {d : ℝ} (hd : 1 ≤ d) (hr : 0 ≤ r) (hy : y ≤ 1) (E : ℝ) :
    profile (d*r) y E ≤ d * profile r y E := by
  rw [profile, profile, Real.mul_rpow (zero_le_one.trans hd) hr, mul_add d, mul_assoc d r E]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hd hy)
    (Real.rpow_nonneg hr _)) _

private theorem profile_power {p : ℝ} (hr : 1 ≤ r) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hE : 0 ≤ E) :
    (profile r y E) ^ p ≤ 2 * profile r (y*p) E := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have ht := mul_nonneg hr0 hE
  have h : (r*E)^p ≤ 1 + r*E := by
    rcases le_total (r*E) 1 with h | h
    · exact (Real.rpow_le_one ht h hp).trans (le_add_of_nonneg_right ht)
    · exact (Real.rpow_le_self_of_one_le h hp').trans (le_add_of_nonneg_left zero_le_one)
  refine (Real.rpow_add_le_add_rpow (Real.rpow_nonneg hr0 _) ht hp hp').trans ?_
  rw [← Real.rpow_mul hr0, profile]
  linarith [Real.one_le_rpow hr (mul_nonneg hy hp)]

/-- The innermost box gives the fractional power of Y in `ou:rec`. -/
theorem near_bound {A : ℝ} (ha : 0 < α) (ha' : α < 1) (hr : 1 ≤ r)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hE : 0 ≤ E) (hP : 1 ≤ P)
    (hA : 0 ≤ A) (h : A ≤ P * profile (4*r) y E) :
    A ^ (1-α) ≤ 8 * P * profile r (y * (1-α)) E := by
  have hp : 0 ≤ 1-α := by linarith
  have hp' : 1-α ≤ 1 := by linarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hx := profile_dilate (show (1:ℝ) ≤ 4 by norm_num) (zero_le_one.trans hr) hy' E
  have hl : A ≤ 4 * P * profile r y E := by
    linarith only [h, mul_le_mul_of_nonneg_left hx hP0]
  have hf : 1 ≤ 4 * P := by linarith
  have hprof := zero_le_one.trans (profile_ge_one hr hy hE)
  calc
    _ ≤ (4 * P * profile r y E) ^ (1-α) := Real.rpow_le_rpow hA hl hp
    _ = (4 * P) ^ (1-α) * profile r y E ^ (1-α) :=
      Real.mul_rpow (zero_le_one.trans hf) hprof
    _ ≤ (4 * P) * (2 * profile r (y*(1-α)) E) :=
      mul_le_mul (Real.rpow_le_self_of_one_le hf hp')
        (profile_power hr hy hp hp' hE) (Real.rpow_nonneg hprof _) (zero_le_one.trans hf)
    _ = _ := by ring

/-- A whole dyadic shell costs at most 2^(-iα) times a bound independent of i. -/
theorem shell_profile {d : ℝ} (ha : 0 < α) (hr : 1 ≤ r) (hy : y ≤ 1)
    (hd : 1 ≤ d) (hE : 0 ≤ E) :
    r * ((d*r) ^ (-1-α) * profile (d*r) y E) ≤
      d ^ (-α) * profile r (y*(1-α)) E := by
  have hr0 := zero_lt_one.trans_le hr
  have hd0 := zero_lt_one.trans_le hd
  have hpos := mul_pos hd0 hr0
  have hkey : (d*r) ^ (-1-α) * profile (d*r) y E =
      (d*r) ^ (-α) * ((d*r) ^ (y-1) + E) := by
    rw [profile, mul_add, mul_add, ← Real.rpow_add hpos, ← Real.rpow_add hpos,
      ← mul_assoc ((d*r)^(-1-α)) (d*r) E, ← Real.rpow_add_one hpos.ne',
      show -1-α+1 = -α by ring, show -1-α+y = -α+(y-1) by ring]
  have hfac : r * (r ^ (-α) * (r ^ (y-1) + E)) ≤ profile r (y*(1-α)) E := by
    rw [mul_add, mul_add, ← Real.rpow_add hr0, mul_comm r (_ ^ _), ← Real.rpow_add_one hr0.ne',
      show -α + (y - 1) + 1 = y - α by ring, profile]
    apply add_le_add
    · exact Real.rpow_le_rpow_of_exponent_le hr (by nlinarith)
    · apply mul_le_mul_of_nonneg_left _ hr0.le
      exact mul_le_of_le_one_left hE (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith))
  have hbase := le_mul_of_one_le_left hr0.le hd
  calc
    _ = r * ((d*r) ^ (-α) * ((d*r) ^ (y-1) + E)) := by rw [hkey]
    _ ≤ r * ((d*r) ^ (-α) * (r ^ (y-1) + E)) := by
      apply mul_le_mul_of_nonneg_left _ hr0.le
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hpos.le _)
      exact add_le_add_left (Real.rpow_le_rpow_of_nonpos hr0 hbase (by linarith)) _
    _ = d ^ (-α) * (r * (r ^ (-α) * (r ^ (y-1) + E))) := by
      rw [Real.mul_rpow hd0.le hr0.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg hd0.le _)

/-- Cost of summing over every dyadic shell. -/
def geom (α : ℝ) := (1 - (2:ℝ) ^ (-α))⁻¹

theorem geom_pos (ha : 0 < α) : 0 < geom α :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr ha)))

theorem shell_sum {Y : ℝ → ℝ} (ha : 0 < α) (ha' : α < 1)
    (hr : 1 ≤ r) (hy : 0 ≤ y) (hy' : y ≤ 1) (hE : 0 ≤ E) (hP : 1 ≤ P)
    (s : Finset ℕ) (h : ∀ i ∈ s, Y (2 * (2^i*r)) ≤ P * profile (2 * (2^i*r)) y E) :
    r * ∑ i ∈ s, (2^i*r) ^ (-1-α) * Y (2 * (2^i*r)) ≤
      2 * geom α * P * profile r (y*(1-α)) E := by
  have hr0 := zero_le_one.trans hr
  have hP0 := zero_le_one.trans hP
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num)
    (neg_lt_zero.mpr ha)
  have hq0 := Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (-α)
  have hsum : ∑ i ∈ s, ((2 : ℝ)^(-α))^i ≤ geom α := by
    unfold geom
    rw [← tsum_geometric_of_lt_one hq0 hq]
    exact (summable_geometric_of_lt_one hq0 hq).sum_le_tsum s (fun i _ => pow_nonneg hq0 i)
  have hz := zero_le_one.trans (profile_ge_one hr (mul_nonneg hy (by linarith : 0 ≤ 1-α)) hE)
  calc
    _ ≤ ∑ i ∈ s, ((2:ℝ)^(-α))^i * (2 * P * profile r (y*(1-α)) E) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hd : 1 ≤ (2 : ℝ)^i := one_le_pow₀ one_le_two
      have hpow := mul_nonneg (zero_le_one.trans hd) hr0
      have hY : Y (2 * (2^i*r)) ≤ 2 * P * profile (2^i*r) y E := by
        have hp := profile_dilate (show (1:ℝ) ≤ 2 by norm_num) hpow hy' E
        linarith only [h i hi, mul_le_mul_of_nonneg_left hp hP0]
      calc
        _ ≤ r * ((2^i*r) ^ (-1-α) * (2 * P * profile (2^i*r) y E)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hpow _)) hr0
        _ = (r * ((2^i*r) ^ (-1-α) * profile (2^i*r) y E)) * (2 * P) := by ring
        _ ≤ ((2^i:ℝ) ^ (-α) * profile r (y*(1-α)) E) * (2 * P) :=
          mul_le_mul_of_nonneg_right (shell_profile ha hr hy' hd hE) (by positivity)
        _ = _ := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ) (-α)]
          ring
    _ = (∑ i ∈ s, ((2:ℝ)^(-α))^i) * (2 * P * profile r (y*(1-α)) E) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ geom α * (2 * P * profile r (y*(1-α)) E) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

/-- A shell index set can be any finite subset of the admissible dyadic shells.
In particular this covers the full set from `ou:rec` and the empty sum when
the innermost box already reaches the outer radius. -/
def ShellRecurrence (Y : ℝ → ℝ) (α Q R : ℝ) : Prop :=
  ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ R → Q ^ (10/α) ≤ ρ →
    let r := 2 * Q^4 * ρ
    ∃ s : Finset ℕ, (∀ i ∈ s, 2 ≤ i ∧ 2 * (2^i * r) ≤ R) ∧
      Y ρ ≤ Q^3 * (1 + (if 4*r ≤ R then Y (4*r) ^ (1-α) else 0) +
        r * (∑ i ∈ s, (2^i*r) ^ (-1-α) * Y (2 * (2^i*r))) + r * R^(-α))

/-- An explicit threshold, independent of the iteration number and the outer radius. -/
def threshold (α : ℝ) := 2 * (10 + 2 * geom α)

theorem threshold_ge_one (ha : 0 < α) : 1 ≤ threshold α := by
  unfold threshold
  linarith [geom_pos ha]

variable {R : ℝ} {Y : ℝ → ℝ}

/-- The heart of the iteration. One use of `ou:rec` gains a factor 1-α in
the exponent and costs a factor Q⁸ in the coefficient. -/
theorem improve (ha : 0 < α) (ha' : α < 1) (hQ : threshold α ≤ Q)
    (hR : 1 ≤ R) (hY : ∀ r, 1 ≤ r → r ≤ R → 0 ≤ Y r ∧ Y r ≤ r)
    (hrec : ShellRecurrence Y α Q R)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hP : Q ^ (10/α) ≤ P)
    (h : ∀ r, 1 ≤ r → r ≤ R → Y r ≤ P * profile r y (R ^ (-α)))
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ R) :
    Y ρ ≤ P * Q^8 * profile ρ (y*(1-α)) (R ^ (-α)) := by
  have hQ1 := (threshold_ge_one ha).trans hQ
  have hQ0 := zero_le_one.trans hQ1
  have hP1 : 1 ≤ P := (Real.one_le_rpow hQ1 (by positivity : 0 ≤ 10/α)).trans hP
  have hP0 := zero_le_one.trans hP1
  have hE := Real.rpow_nonneg (zero_le_one.trans hR) (-α)
  have hz : 0 ≤ y*(1-α) := mul_nonneg hy (by linarith)
  have hz' : y*(1-α) ≤ 1 := (mul_le_of_le_one_right hy (by linarith : 1-α ≤ 1)).trans hy'
  have hpρ := profile_ge_one hρ hz hE
  rcases le_total ρ (Q ^ (10/α)) with hsmall | hlarge
  · exact ((hY ρ hρ hρ').2.trans hsmall).trans (hP.trans
      ((le_mul_of_one_le_right hP0 (one_le_pow₀ hQ1 (n := 8))).trans
        (le_mul_of_one_le_right (by positivity) hpρ)))
  let r := 2 * Q^4 * ρ
  have hd : 1 ≤ 2 * Q^4 := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hQ1)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hd hρ
  have hprof := profile_ge_one hr hz hE
  have hprod := one_le_mul_of_one_le_of_one_le hP1 hprof
  have hterm : r * R ^ (-α) ≤ P * profile r (y*(1-α)) (R ^ (-α)) :=
    (le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hr) _)).trans
      (le_mul_of_one_le_left (zero_le_one.trans hprof) hP1)
  obtain ⟨s, hs, hstep⟩ := hrec ρ hρ hρ' hlarge
  have hnear : (if 4*r ≤ R then Y (4*r) ^ (1-α) else 0) ≤
      8 * P * profile r (y*(1-α)) (R ^ (-α)) := by
    split
    · next h4 =>
      have hl : 1 ≤ 4*r := by linarith
      exact near_bound ha ha' hr hy hy' hE hP1 (hY _ hl h4).1 (h _ hl h4)
    · have := zero_le_one.trans hprof
      positivity
  have hshell := shell_sum (Y := Y) ha ha' hr hy hy' hE hP1 s (fun i hi =>
    h _ (one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr)) (hs i hi).2)
  have hg := geom_pos ha
  calc
    Y ρ ≤ Q^3 * (1 + (if 4*r ≤ R then Y (4*r) ^ (1-α) else 0) +
        r * (∑ i ∈ s, (2^i*r) ^ (-1-α) * Y (2 * (2^i*r))) + r * R^(-α)) := hstep
    _ ≤ Q^3 * ((10 + 2 * geom α) * P * profile r (y*(1-α)) (R ^ (-α))) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hQ0 _)
      linarith only [hprod, hnear, hshell, hterm]
    _ ≤ Q^3 * ((10 + 2 * geom α) * P * (2 * Q^4 * profile ρ (y*(1-α)) (R ^ (-α)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (profile_dilate hd (zero_le_one.trans hρ) hz' _)
          (by positivity)) (by positivity)
    _ = threshold α * (P * Q^7 * profile ρ (y*(1-α)) (R ^ (-α))) := by
      unfold threshold
      ring
    _ ≤ Q * (P * Q^7 * profile ρ (y*(1-α)) (R ^ (-α))) := by
      have := zero_le_one.trans hpρ
      exact mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by ring

/-- Formula `ou:Yn` at every iteration number, with the exponents of `ou:spread`. -/
theorem iterate (ha : 0 < α) (ha' : α < 1) (hQ : threshold α ≤ Q)
    (hR : 1 ≤ R) (hY : ∀ r, 1 ≤ r → r ≤ R → 0 ≤ Y r ∧ Y r ≤ r)
    (hrec : ShellRecurrence Y α Q R) (n : ℕ) :
    ∀ ρ, 1 ≤ ρ → ρ ≤ R →
      Y ρ ≤ Q ^ (10 / α + 8 * n) * profile ρ ((1-α) ^ n) (R ^ (-α)) := by
  have hQ1 := (threshold_ge_one ha).trans hQ
  have hQpos := zero_lt_one.trans_le hQ1
  induction n with
  | zero =>
    intro ρ hρ hρ'
    have hE := Real.rpow_nonneg (zero_le_one.trans hR) (-α)
    simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, profile, Real.rpow_one]
    exact ((hY ρ hρ hρ').2.trans
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hρ) hE))).trans
      (le_mul_of_one_le_left (by have := zero_le_one.trans hρ; positivity)
        (Real.one_le_rpow hQ1 (by positivity)))
  | succ n ih =>
    intro ρ hρ hρ'
    have hsmall : Q ^ (10/α) ≤ Q ^ (10/α + 8*n) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (le_add_of_nonneg_right (by positivity))
    have h := improve ha ha' hQ hR hY hrec (pow_nonneg (sub_nonneg.mpr ha'.le) n)
      (pow_le_one₀ (sub_nonneg.mpr ha'.le) (by linarith) (n := n)) hsmall ih ρ hρ hρ'
    rw [pow_succ, Nat.cast_succ, show 10 / α + 8 * ((n:ℝ)+1) = (10 / α + 8*n) + 8 by ring,
      Real.rpow_add hQpos]
    simpa using h

/-- The scalar implication `ou:rec` → `ou:Y` in Lemma 6.19. The power of Q
is exactly C_Y = 10/α + 8 n_α, with n_α minimal by `count_le_iff`. -/
theorem spread (ha : 0 < α) (ha' : α < 1) (hQ : threshold α ≤ Q)
    (hR : 1 ≤ R) (hY : ∀ r, 1 ≤ r → r ≤ R → 0 ≤ Y r ∧ Y r ≤ r)
    (hrec : ShellRecurrence Y α Q R)
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ R) :
    Y ρ ≤ Q ^ (10 / α + 8 * count α) * (ρ ^ (α / 4) + ρ * R ^ (-α)) := by
  have hQ0 := zero_le_one.trans ((threshold_ge_one ha).trans hQ)
  exact (iterate ha ha' hQ hR hY hrec (count α) ρ hρ hρ').trans
    (mul_le_mul_of_nonneg_left
      (add_le_add_left (Real.rpow_le_rpow_of_exponent_le hρ (count_spec ha ha')) _)
      (Real.rpow_nonneg hQ0 _))

open MeasureTheory Set Real Metric

/-! ## The far part of the kernel in the first step -/

/-- The exact set of allowed shells is finite and covers up to R/2.
Closed lower faces are harmless when constructing a majorant. -/
theorem dyadic_cover (hr : 0 < r) (R : ℝ) :
    ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ 2 ≤ i ∧ 2 * (2^i * r) ≤ R) ∧
      ∀ x : ℝ, 4 * r ≤ x → x ≤ R / 2 →
        ∃ i ∈ s, 2^i * r ≤ x ∧ x < 2 * (2^i * r) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / r) (show (1:ℝ) < 2 by norm_num)
  let s := (Finset.range N).filter fun i => 2 ≤ i ∧ 2 * (2^i * r) ≤ R
  have hs (i : ℕ) : i ∈ s ↔ 2 ≤ i ∧ 2 * (2^i * r) ≤ R := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine and_iff_right_of_imp ?_
    intro h
    rw [← pow_lt_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)]
    refine lt_of_le_of_lt ((le_div_iff₀ hr).mpr ?_) hN
    linarith [show 0 < (2 : ℝ)^i * r by positivity]
  refine ⟨s, hs, ?_⟩
  intro x hx hx'
  obtain ⟨i, hlo, hhi⟩ := exists_nat_pow_near (show 1 ≤ x/r by rw [le_div_iff₀ hr]; linarith)
    (show (1:ℝ) < 2 by norm_num)
  have hi : 2 ≤ i := by
    by_contra! h
    have hh : x/r < 2^2 :=
      hhi.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h))
    rw [div_lt_iff₀ hr] at hh
    linarith
  rw [le_div_iff₀ hr] at hlo
  rw [pow_succ, div_lt_iff₀ hr] at hhi
  exact ⟨i, (hs i).mpr ⟨hi, by linarith⟩, hlo, by linarith⟩

local notation "P₂" => ℝ × ℝ

local instance : (volume : Measure P₂).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

private theorem square_mass : volume.real (ball (0 : P₂) 1) = 4 := by
  change volume.real (ball ((0 : ℝ), (0 : ℝ)) 1) = 4
  rw [← ball_prod_same, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, Real.volume_real_ball (by norm_num)]
  norm_num

/-- Integrable majorant past the outermost complete shell. -/
def tail (α A : ℝ) (z : P₂) : ℝ := (Ioi A).indicator (fun u => u ^ (-2-α)) ‖z‖

theorem tail_nonneg (α A : ℝ) (z : P₂) : 0 ≤ tail α A z := by
  by_cases h : ‖z‖ ∈ Ioi A
  · rw [tail, Set.indicator_of_mem h]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · rw [tail, Set.indicator_of_notMem h]

theorem tail_mass (ha : 0 < α) {A : ℝ} (hA : 0 < A) :
    Integrable (tail α A) ∧ (∫ z, tail α A z) = 8 / α * A ^ (-α) := by
  let f : ℝ → ℝ := (Ioi A).indicator (fun u => u ^ (-2-α))
  let g : ℝ → ℝ := (Ioi A).indicator (fun u => u ^ (-1-α))
  have hd : Module.finrank ℝ P₂ = 2 := by simp [Module.finrank_prod]
  have heq : EqOn (fun u : ℝ => u ^ (2-1 : ℕ) • f u) g (Ioi 0) := by
    intro u hu
    have hp : 0 < u := hu
    by_cases h : u ∈ Ioi A
    · simp only [f, g, Set.indicator_of_mem h, Nat.reduceSub, pow_one, smul_eq_mul]
      rw [mul_comm, ← Real.rpow_add_one hp.ne', show -2 - α + 1 = -1 - α by ring]
    · simp [f, g, Set.indicator_of_notMem h]
  have hgt : -1-α < -1 := by linarith
  constructor
  · change Integrable (fun z : P₂ => f ‖z‖)
    rw [integrable_fun_norm_addHaar volume (f := f), hd,
        integrableOn_congr_fun heq measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt hgt hA)).integrableOn
  · change (∫ z : P₂, f ‖z‖) = _
    rw [integral_fun_norm_addHaar volume f, hd, square_mass,
      setIntegral_congr_fun measurableSet_Ioi heq]
    unfold g
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hA.le), integral_Ioi_rpow_of_lt hgt hA,
      show -1-α+1 = -α by ring, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- On the shell a ≤ ‖z‖ < 2a the relevant support is contained in this rectangle. -/
def rectangle (a h : ℝ) : Set P₂ := Icc (-(2*a)) (2*a) ×ˢ Icc (-h) h

theorem rectangle_mass {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    volume.real (rectangle a h) = 8 * a * h := by
  rw [rectangle, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
  ring

def shell (α a h : ℝ) := (rectangle a h).indicator (fun _ => a ^ (-2-α))

theorem shell_NN {a : ℝ} (ha : 0 ≤ a) (h α : ℝ) (z : P₂) :
    0 ≤ shell α a h z :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg ha _) _

theorem shell_mass (α : ℝ) {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    Integrable (shell α a h) ∧ (∫ z, shell α a h z) = 8 * (a ^ (-1-α) * h) := by
  have hm : MeasurableSet (rectangle a h) := measurableSet_Icc.prod measurableSet_Icc
  have hc : IsCompact (rectangle a h) := isCompact_Icc.prod isCompact_Icc
  constructor
  · rw [shell, integrable_indicator_iff hm]
    exact integrableOn_const hc.measure_lt_top.ne
  · rw [shell, integral_indicator_const _ hm, rectangle_mass ha.le hh, smul_eq_mul]
    calc
      _ = 8 * ((a ^ (-2-α) * a) * h) := by ring
      _ = _ := by rw [← Real.rpow_add_one ha.ne', show -2-α+1 = -1-α by ring]


/-- The kernel after odd cancellation is bounded by C times the inverse
(2+α)-power of the radius. The constant C may contain the factor ρ₁.
One shell family covers all such integrands, so time dependence can be
introduced after this choice. The integral is absolutely controlled. -/
theorem outside_integral (ha : 0 < α) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (hY : ∀ a, 1 ≤ a → a ≤ R → 0 ≤ Y a) :
    ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ 2 ≤ i ∧ 2 * (2^i * r) ≤ R) ∧
      ∀ (f : P₂ → P₂) (C : ℝ), 0 ≤ C → AEStronglyMeasurable f volume →
        (∀ z, f z ≠ 0 → 4*r ≤ ‖z‖ ∧ ‖f z‖ ≤ C * ‖z‖ ^ (-2-α) ∧
          ∀ a, ‖z‖ ≤ a → a ≤ R → |z.2| ≤ Y a) →
        Integrable f ∧
        (∫ z, ‖f z‖) ≤ C * (8 / α * (R/2) ^ (-α) +
          8 * ∑ i ∈ s, (2^i*r) ^ (-1-α) * Y (2 * (2^i*r))) := by
  have hr0 := zero_lt_one.trans_le hr
  obtain ⟨s, hs, hcover⟩ := dyadic_cover hr0 R
  refine ⟨s, hs, ?_⟩
  let M (i : ℕ) := shell α (2^i*r) (Y (2 * (2^i*r)))
  have ht := tail_mass ha (show 0 < R/2 by linarith)
  have hm (i : ℕ) (hi : i ∈ s) := shell_mass α (show 0 < (2 : ℝ)^i * r by positivity)
    (hY _ (one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr)) ((hs i).mp hi).2)
  have hmi : ∀ i ∈ s, Integrable (M i) := fun i hi => (hm i hi).1
  have hsum := integrable_finsetSum s hmi
  have hnn (z : P₂) (i : ℕ) (_hi : i ∈ s) : 0 ≤ M i z :=
    shell_NN (by positivity) _ _ _
  intro f C hC hf hb
  have hmaj (z : P₂) : ‖f z‖ ≤ C * (tail α (R/2) z + ∑ i ∈ s, M i z) := by
    by_cases hzero : f z = 0
    · rw [hzero, norm_zero]
      exact mul_nonneg hC (add_nonneg (tail_nonneg _ _ _) (Finset.sum_nonneg (hnn z)))
    obtain ⟨hl, hu, hy⟩ := hb z hzero
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rcases lt_or_ge (R/2) ‖z‖ with hfar | hmid
    · rw [tail, indicator_of_mem (mem_Ioi.mpr hfar)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (hnn z))
    obtain ⟨i, hi, hlo, hhi⟩ := hcover ‖z‖ hl hmid
    have hx : |z.1| ≤ 2 * (2^i*r) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hhi
      exact (le_max_left _ _).trans hhi.le
    have hz : z ∈ rectangle (2^i*r) (Y (2*(2^i*r))) :=
      ⟨abs_le.mp hx, abs_le.mp (hy _ hhi.le ((hs i).mp hi).2)⟩
    refine le_trans ?_ (le_add_of_nonneg_left (tail_nonneg _ _ _))
    refine le_trans ?_ (Finset.single_le_sum (hnn z) hi)
    unfold M shell
    rw [indicator_of_mem hz]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
  have hmj := (ht.1.add hsum).const_mul C
  have hf' := hmj.mono' hf (Filter.Eventually.of_forall hmaj)
  refine ⟨hf', (integral_mono hf'.norm hmj hmaj).trans (le_of_eq ?_)⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add ht.1 hsum, ht.2, integral_finsetSum s hmi,
    Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl (fun i hi => (hm i hi).2)


/-- The fallback estimate when the innermost box has passed the outer scale. -/
theorem beyond (ha : 0 < α) (ha' : α < 1) (hr : 0 < r) (hR : 0 < R)
    (hout : R ≤ 4*r) : r ^ (1-α) ≤ 4 * (r * R ^ (-α)) := by
  have h1 : R ^ α ≤ 4 * r ^ α := by
    calc
      _ ≤ (4*r) ^ α := Real.rpow_le_rpow hR.le hout ha.le
      _ = (4:ℝ)^α * r^α := Real.mul_rpow (by norm_num) hr.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) ha'.le) (Real.rpow_nonneg hr.le _)
  rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_neg hR.le, ← div_eq_mul_inv,
    ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hR _)]
  linarith only [mul_le_mul_of_nonneg_left h1 hr.le]

/-- The margin 3 − 25/9 − 1/10 absorbs all fixed constants. -/
theorem transport_gain {A T K H : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hQ : 1 ≤ Q)
    (hT : T ≤ Q^(1/10:ℝ)) (hH : 0 ≤ H) (hHmax : H ≤ Q^(25/9:ℝ))
    (hc : 3 + 2*K ≤ Q^(11/90:ℝ)) :
    5/4 + (1 + 2*H*(K*A))*T ≤ Q^3 * (1+A) := by
  have hqp := zero_lt_one.trans_le hQ
  have ht := Real.one_le_rpow hQ (show (0:ℝ) ≤ 1/10 by norm_num)
  have hd := Real.one_le_rpow hQ (show (0:ℝ) ≤ 25/9 by norm_num)
  have hht := le_mul_of_one_le_left (zero_le_one.trans ht) hd
  have hht1 := ht.trans hht
  have hcoef : (3 + 2*K) * (Q^(25/9:ℝ) * Q^(1/10:ℝ)) ≤ Q^3 := by
    calc
      _ ≤ Q^(11/90:ℝ) * (Q^(25/9:ℝ) * Q^(1/10:ℝ)) :=
        mul_le_mul_of_nonneg_right hc (zero_le_one.trans hht1)
      _ = _ := by rw [← Real.rpow_add hqp, ← Real.rpow_add hqp]; norm_num
  calc
    _ ≤ 5/4 + (1 + 2*H*(K*A))*Q^(1/10:ℝ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hT (by positivity)) _
    _ ≤ 5/4 + (1 + 2*Q^(25/9:ℝ)*(K*A))*Q^(1/10:ℝ) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans ht)
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHmax two_pos.le)
        (mul_nonneg hK hA)
    _ ≤ (3 + 2*K) * (Q^(25/9:ℝ) * Q^(1/10:ℝ)) * (1+A) := by
      have h0 := zero_le_one.trans hht1
      linarith only [hht1, hht, mul_nonneg hK h0, mul_nonneg hA h0]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Fixed multiple needed to include the corner case, the shells and the outer tail. -/
def cost (α C : ℝ) := 8*C + C*(8 / α)*(2:ℝ)^α

/-- Raw bounds along a backward trajectory. The exterior strips cost at most one.
When 4r ≤ R the near part is estimated by the strip integral and the far part
is represented by a measurable integrand f after odd cancellation.
Otherwise only the global Hölder bound is used. -/
def velocityControl (α H C r R : ℝ) (Y : ℝ → ℝ) (v : ℝ) : Prop :=
  if 4*r ≤ R then
    ∃ f : P₂ → P₂, AEStronglyMeasurable f volume ∧
      (∀ z, f z ≠ 0 → 4*r ≤ ‖z‖ ∧ ‖f z‖ ≤ C * r * ‖z‖ ^ (-2-α) ∧
        ∀ a, ‖z‖ ≤ a → a ≤ R → |z.2| ≤ Y a) ∧
      |v| ≤ 1 + 2 * H * (C * (Y (4*r)) ^ (1-α) + ‖∫ z, f z‖)
  else |v| ≤ 1 + 2 * H * (C * r ^ (1-α))

/-- `ou:Yint` and the unsummed kernel estimates imply `ou:rec`.
The set S ρ consists of absolute vertical coordinates in the support of
the transported strip, within the box of radius ρ and at any allowed time. -/
theorem recurrence_of_paths {S : ℝ → Set ℝ} {T H C : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (hT : T ≤ Q^(1/10:ℝ)) (hH : 0 ≤ H) (hHmax : H ≤ Q^(25/9:ℝ))
    (hC : 0 ≤ C) (hc : 3 + 2 * cost α C ≤ Q^(11/90:ℝ))
    (hY : ∀ a, 1 ≤ a → a ≤ R → 0 ≤ Y a)
    (hsup : ∀ ρ, 1 ≤ ρ → ρ ≤ R → IsLUB (S ρ) (Y ρ))
    (hpath : ∀ ρ, 1 ≤ ρ → ρ ≤ R → Q ^ (10/α) ≤ ρ → ∀ y ∈ S ρ,
      ∃ t ∈ Set.Icc 0 T, ∃ v : ℝ → ℝ, y ≤ 5/4 + ∫ u in Set.Ioc 0 t, |v u| ∧
        ∀ u ∈ Set.Ioc 0 t, velocityControl α H C (2*Q^4*ρ) R Y (v u)) :
    ShellRecurrence Y α Q R := by
  intro ρ hρ hρ' hρQ
  let r := 2*Q^4*ρ
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hQ)) hρ
  have hrp := zero_lt_one.trans_le hr
  have hRp := zero_lt_one.trans_le hR
  obtain ⟨s, hs, hout⟩ := outside_integral ha hr hR hY
  refine ⟨s, fun i hi => (hs i).mp hi, ?_⟩
  let B := ∑ i ∈ s, (2^i*r) ^ (-1-α) * Y (2 * (2^i*r))
  let N := if 4*r ≤ R then Y (4*r) ^ (1-α) else 0
  let A := N + r*B + r*R^(-α)
  let K := cost α C
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (by positivity)
      (hY _ (one_le_mul_of_one_le_of_one_le one_le_two
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr)) ((hs i).mp hi).2)
  have hN : 0 ≤ N := by
    unfold N
    split
    · next h => exact Real.rpow_nonneg (hY _ (by linarith) h) _
    · exact le_rfl
  have hA : 0 ≤ A := by unfold A; positivity
  have hk : 8*C ≤ K := le_add_of_nonneg_right (by positivity)
  have hk' : C*(8/α)*(2:ℝ)^α ≤ K := le_add_of_nonneg_left (by positivity)
  have hK : 0 ≤ K := by linarith
  apply (hsup _ hρ hρ').2
  intro y hy
  obtain ⟨t, ht, v, hv, hvu⟩ := hpath _ hρ hρ' hρQ y hy
  have hvel (u : ℝ) (hu : u ∈ Set.Ioc 0 t) : ‖|v u|‖ ≤ 1 + 2*H*(K*A) := by
    rw [Real.norm_eq_abs, abs_abs]
    have hv' : velocityControl α H C r R Y (v u) := hvu u hu
    unfold velocityControl at hv'
    split at hv'
    · next hrR =>
      obtain ⟨f, hf, hsupp, hbound⟩ := hv'
      have he := (norm_integral_le_integral_norm f).trans (hout f (C*r) (by positivity) hf hsupp).2
      refine hbound.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
      have htail : (R/2)^(-α) = R ^ (-α) * (2:ℝ)^α := by
        rw [Real.div_rpow hRp.le two_pos.le, Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num),
          div_inv_eq_mul]
      rw [htail] at he
      have hnm : N = Y (4*r) ^ (1-α) := ite_eq_left hrR
      rw [← hnm]
      change ‖∫ z, f z‖ ≤ C * r * (8 / α * (R ^ (-α) * (2:ℝ)^α) + 8*B) at he
      unfold A
      linarith only [he, mul_le_mul_of_nonneg_right (show C ≤ K by linarith) hN,
        mul_le_mul_of_nonneg_right hk (mul_nonneg hrp.le hB),
        mul_le_mul_of_nonneg_right hk' (mul_nonneg hrp.le (Real.rpow_nonneg hRp.le (-α)))]
    · next hrR =>
      refine hv'.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
      have hsmall : r * R^(-α) ≤ A := le_add_of_nonneg_left (by positivity)
      calc
        _ ≤ C * (4 * (r * R ^ (-α))) :=
          mul_le_mul_of_nonneg_left (beyond ha ha' hrp hRp (not_le.mp hrR).le) hC
        _ = (4*C) * (r * R ^ (-α)) := by ring
        _ ≤ _ := mul_le_mul (by linarith) hsmall (by positivity) hK
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hvel
  rw [Real.volume_real_Ioc_of_le ht.1] at hi
  have hg := transport_gain hA hK hQ (ht.2.trans hT) hH hHmax hc
  change y ≤ Q^3 * (1 + N + r*B + r * R ^ (-α))
  rw [show 1 + N + r*B + r * R ^ (-α) = 1+A by unfold A; ring]
  linarith only [hv, (Real.le_norm_self _).trans hi, hg]



/-- U is the union over the allowed times of the supports of the transported
strip. The maximum norm selects the square appearing in the definition of Y. -/
def heights (U : Set P₂) (r : ℝ) : Set ℝ := {a | ∃ z ∈ U, ‖z‖ ≤ r ∧ a = |z.2|}

def height (U : Set P₂) (r : ℝ) := sSup (heights U r)

theorem height_spec {U : Set P₂} (h0 : 0 ∈ U) (hr : 0 ≤ r) :
    IsLUB (heights U r) (height U r) ∧ 0 ≤ height U r ∧ height U r ≤ r := by
  have hzero : 0 ∈ heights U r := ⟨0, h0, by simpa, by simp⟩
  have hub : r ∈ upperBounds (heights U r) := by
    rintro _ ⟨z, _, hz, rfl⟩
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
    exact (le_max_right _ _).trans hz
  have h := isLUB_csSup (show (heights U r).Nonempty from ⟨0, hzero⟩) ⟨r, hub⟩
  exact ⟨h, h.1 hzero, h.2 hub⟩

/-- `ou:Yint`, including a trajectory with terminal time zero. -/
theorem vertical_integral {t : ℝ} {y v : ℝ → ℝ}
    (ht : 0 ≤ t) (hi : |y 0| ≤ 5/4) (hcont : ContinuousOn y (Set.Icc 0 t))
    (hd : ∀ u ∈ Set.Ioo 0 t, HasDerivAt y (v u) u)
    (hint : IntervalIntegrable v volume 0 t) :
    |y t| ≤ 5/4 + ∫ u in Set.Ioc 0 t, |v u| := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hd hint
  rw [intervalIntegral.integral_of_le ht] at he
  have hm := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc 0 t)) v
  simp only [Real.norm_eq_abs, he] at hm
  have htri := abs_add_le (y 0) (y t - y 0)
  rw [add_sub_cancel] at htri
  linarith

/-- The conclusion of Lemma 6.19 from the path and kernel bounds. In particular
no recursive estimate for Y is required as an input. -/
theorem controlled_spread {U : Set P₂} {T H C : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hQ : threshold α ≤ Q) (hR : 1 ≤ R)
    (hT : T ≤ Q^(1/10:ℝ)) (hH : 0 ≤ H) (hHmax : H ≤ Q^(25/9:ℝ))
    (hC : 0 ≤ C) (hc : 3 + 2 * cost α C ≤ Q^(11/90:ℝ))
    (h0 : 0 ∈ U)
    (hpath : ∀ ρ, 1 ≤ ρ → ρ ≤ R → Q ^ (10/α) ≤ ρ → ∀ z ∈ U, ‖z‖ ≤ ρ →
      ∃ t ∈ Set.Icc 0 T, ∃ y v : ℝ → ℝ, y t = z.2 ∧ |y 0| ≤ 5/4 ∧
        ContinuousOn y (Set.Icc 0 t) ∧ (∀ u ∈ Set.Ioo 0 t, HasDerivAt y (v u) u) ∧
        IntervalIntegrable v volume 0 t ∧
        ∀ u ∈ Set.Ioc 0 t, velocityControl α H C (2*Q^4*ρ) R (height U) (v u))
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ R) :
    height U ρ ≤ Q ^ (10 / α + 8 * count α) * (ρ ^ (α / 4) + ρ * R ^ (-α)) := by
  have hh (r : ℝ) (hr : 1 ≤ r) := height_spec h0 (zero_le_one.trans hr)
  apply spread ha ha' hQ hR (fun r hr _ => (hh r hr).2) _ ρ hρ hρ'
  apply recurrence_of_paths (S := heights U) ha ha' ((threshold_ge_one ha).trans hQ)
    hR hT hH hHmax hC hc (fun r hr _ => (hh r hr).2.1) (fun r hr _ => (hh r hr).1)
  rintro r hr hr' hmin _ ⟨z, hz, hzr, rfl⟩
  obtain ⟨t, ht, y, v, hy, hi, hcont, hd, hint, hvel⟩ := hpath r hr hr' hmin z hz hzr
  exact ⟨t, ht, v, hy ▸ vertical_integral ht.1 hi hcont hd hint, hvel⟩

end Gsqg.Spread
