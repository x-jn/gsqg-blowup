module

public import Gsqg.Spread

@[expose] public section

/-!
# Direct bound for vertical spreading

Above Q^(10/α) the near term gains Q^(-10) from the fractional power of
its coefficient, and the shells gain the same factor from radial decay.
This contracts the coefficient in the profile 1 + ρ R^(-α) by Q^(-2).
A finite iteration avoids any regularity assumption on the height.
-/

noncomputable section
open MeasureTheory Set Real
namespace Gsqg.Plane.Recovery.SpreadDirect
open Gsqg.Spread

variable {α Q r R E B : ℝ} {Y : ℝ → ℝ}

private theorem gain (ha : 0 < α) (hQ : 1 ≤ Q) (hr : Q ^ (10/α) ≤ r) :
    Q ^ 10 ≤ r ^ α := by
  have h := Real.rpow_le_rpow (by positivity) hr ha.le
  rw [← Real.rpow_mul (zero_le_one.trans hQ), div_mul_cancel₀ _ ha.ne'] at h
  norm_num at h
  exact h

private theorem shell_gain (ha : 0 < α) (hQ : 1 ≤ Q) (hr : 1 ≤ r)
    (hmin : Q ^ (10/α) ≤ r) (hB : 0 ≤ B) (hE : 0 ≤ E) (s : Finset ℕ)
    (h : ∀ i ∈ s, Y (2 * (2^i*r)) ≤ B * (1 + 2 * (2^i*r) * E)) :
    r * ∑ i ∈ s, (2^i*r) ^ (-1-α) * Y (2 * (2^i*r)) ≤
      2 * geom α * (B / Q^10) * (1 + r*E) := by
  have hp := zero_lt_one.trans_le hr
  have hq := zero_lt_one.trans_le hQ
  have hgain : r ^ (-α) ≤ (Q^10)⁻¹ := by
    rw [Real.rpow_neg hp.le,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (gain ha hQ hmin)
  have ht := Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num)
    (neg_lt_zero.mpr ha)
  have ht0 := Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (-α)
  have hsum : ∑ i ∈ s, ((2 : ℝ)^(-α))^i ≤ geom α := by
    unfold geom
    rw [← tsum_geometric_of_lt_one ht0 ht]
    exact (summable_geometric_of_lt_one ht0 ht).sum_le_tsum s (fun i _ => pow_nonneg ht0 i)
  calc
    _ ≤ ∑ i ∈ s, ((2:ℝ)^(-α))^i * (2 * (B / Q^10) * (1 + r*E)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      let d := (2 : ℝ)^i
      have hd : 1 ≤ d := one_le_pow₀ one_le_two
      have hd0 := zero_lt_one.trans_le hd
      have hd' := mul_pos hd0 hp
      have hy : Y (2 * (d*r)) ≤ d * (2 * B * (1 + r*E)) := by
        refine (h i hi).trans ?_
        change B * (1 + 2 * (d*r) * E) ≤ _
        linarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le one_le_two hd) hB]
      have hdα : d ^ (-α) = ((2:ℝ)^(-α))^i := by
        unfold d
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ) (-α)]
      calc
        _ ≤ r * ((d*r)^(-1-α) * (d * (2 * B * (1 + r*E)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hd'.le _)) hp.le
        _ = ((d*r)^(-1-α) * (d*r)) * (2 * B * (1 + r*E)) := by ring
        _ = d ^ (-α) * r ^ (-α) * (2 * B * (1 + r*E)) := by
          rw [← Real.rpow_add_one hd'.ne',show -1-α+1 = -α by ring,Real.mul_rpow hd0.le hp.le]
        _ ≤ d ^ (-α) * (Q^10)⁻¹ * (2 * B * (1 + r*E)) := by gcongr
        _ = _ := by rw [hdα,div_eq_mul_inv]; ring
    _ = (∑ i ∈ s, ((2:ℝ)^(-α))^i) * (2 * (B / Q^10) * (1 + r*E)) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ geom α * (2 * (B / Q^10) * (1 + r*E)) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

private theorem improve (ha : 0 < α) (hu : α < 1) (hQ : threshold α ≤ Q)
    (hR : 1 ≤ R) (hY : ∀ r, 1 ≤ r → r ≤ R → 0 ≤ Y r ∧ Y r ≤ r)
    (hrec : ShellRecurrence Y α Q R) (hB : Q ^ (10/α) ≤ B)
    (h : ∀ r, 1 ≤ r → r ≤ R → Y r ≤ B * (1 + r * R ^ (-α)))
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ R) (hlarge : Q ^ (10/α) ≤ ρ) :
    Y ρ ≤ B / Q^2 * (1 + ρ * R ^ (-α)) := by
  have hQ1 := (threshold_ge_one ha).trans hQ
  have hq := zero_lt_one.trans_le hQ1
  have hB1 : 1 ≤ B := (Real.one_le_rpow hQ1 (by positivity : 0 ≤ 10/α)).trans hB
  have hBp := zero_lt_one.trans_le hB1
  let Z := B / Q^10
  have hZ : 1 ≤ Z := by
    rw [show Z = B / Q^10 from rfl,le_div_iff₀ (by positivity : 0 < Q^10),one_mul]
    exact (gain ha hQ1 hB).trans (Real.rpow_le_self_of_one_le hB1 hu.le)
  have hZp := zero_lt_one.trans_le hZ
  have hpow : B ^ (1-α) ≤ Z := by
    rw [Real.rpow_sub hBp,Real.rpow_one]
    exact div_le_div_of_nonneg_left hBp.le (by positivity) (gain ha hQ1 hB)
  let E := R ^ (-α)
  have hE : 0 ≤ E := Real.rpow_nonneg (zero_le_one.trans hR) _
  let r := 2 * Q^4 * ρ
  have hd : 1 ≤ 2 * Q^4 := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hQ1)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hd hρ
  have hr0 := zero_le_one.trans hr
  have hρ0 := zero_le_one.trans hρ
  have hmin : Q ^ (10/α) ≤ r := hlarge.trans (le_mul_of_one_le_left hρ0 hd)
  obtain ⟨s, hs, hstep⟩ := hrec ρ hρ hρ' hlarge
  have hnear : (if 4*r ≤ R then Y (4*r) ^ (1-α) else 0) ≤
      4 * Z * (1 + r*E) := by
    split
    · next h4 =>
      have hl : 1 ≤ 4*r := by linarith
      have hx : 1 ≤ 1 + 4*r*E := le_add_of_nonneg_right (by positivity)
      calc
        _ ≤ (B * (1 + 4*r*E)) ^ (1-α) :=
          Real.rpow_le_rpow (hY _ hl h4).1 (h _ hl h4) (sub_nonneg.mpr hu.le)
        _ = B ^ (1-α) * (1 + 4*r*E) ^ (1-α) := Real.mul_rpow hBp.le (zero_le_one.trans hx)
        _ ≤ Z * (1 + 4*r*E) := mul_le_mul hpow
          (Real.rpow_le_self_of_one_le hx (by linarith)) (by positivity) hZp.le
        _ ≤ _ := by linarith only [hZp]
    · positivity
  have hshell := shell_gain (Y := Y) ha hQ1 hr hmin hBp.le hE s (fun i hi =>
    h _ (one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr)) (hs i hi).2)
  have hg := geom_pos ha
  have htail : 1 + r*E ≤ Z * (1 + r*E) := le_mul_of_one_le_left (by positivity) hZ
  have hprof : 1 + r*E ≤ 2 * Q^4 * (1 + ρ*E) := by unfold r; linarith only [hd]
  calc
    Y ρ ≤ Q^3 * (1 + (if 4*r ≤ R then Y (4*r) ^ (1-α) else 0) +
        r * (∑ i ∈ s, (2^i*r) ^ (-1-α) * Y (2 * (2^i*r))) + r * E) := hstep
    _ ≤ Q^3 * ((10 + 2 * geom α) * Z * (1 + r*E)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change _ ≤ 2 * geom α * Z * (1 + r*E) at hshell
      linarith only [htail,hnear,hshell,show 0 ≤ Z * (1+r*E) by positivity]
    _ ≤ Q^3 * ((10 + 2 * geom α) * Z * (2 * Q^4 * (1 + ρ*E))) := by gcongr
    _ = threshold α * (Z * Q^7 * (1 + ρ*E)) := by unfold threshold; ring
    _ ≤ Q * (Z * Q^7 * (1 + ρ*E)) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by unfold Z E; field_simp

/-- Direct closure of the scalar recurrence, with no dependence on the
number of scales between the smallest and largest radii. -/
theorem spread (ha : 0 < α) (hu : α < 1) (hQ : threshold α ≤ Q)
    (hR : 1 ≤ R) (hY : ∀ r, 1 ≤ r → r ≤ R → 0 ≤ Y r ∧ Y r ≤ r)
    (hrec : ShellRecurrence Y α Q R) :
    ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ R → Y ρ ≤ Q ^ (10/α) * (1 + ρ * R ^ (-α)) := by
  have hQ1 : 1 < Q := by
    unfold threshold at hQ
    linarith [geom_pos ha]
  have hq := zero_lt_one.trans hQ1
  have hq2 : 1 < Q^2 := one_lt_pow₀ hQ1 (by decide)
  have hE := Real.rpow_nonneg (zero_le_one.trans hR) (-α)
  let T := Q ^ (10/α)
  have hT : 1 ≤ T := Real.one_le_rpow hQ1.le (by positivity)
  have hT0 := zero_le_one.trans hT
  have hp (ρ : ℝ) (hρ : 1 ≤ ρ) : 1 ≤ 1 + ρ * R^(-α) :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hρ) hE)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R hq2
  have h (ρ : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ R) :
      Y ρ ≤ (Q^2)^n * T * (1 + ρ * R^(-α)) :=
    ((hY _ hρ hρ').2.trans (hρ'.trans hn.le)).trans
      ((le_mul_of_one_le_right (by positivity) hT).trans
        (le_mul_of_one_le_right (by positivity) (hp _ hρ)))
  clear hn
  induction n with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ n ih =>
    apply ih
    intro ρ hρ hρ'
    rcases le_total ρ T with hsmall | hlarge
    · exact ((hY _ hρ hρ').2.trans hsmall).trans
        ((le_mul_of_one_le_left hT0 (one_le_pow₀ hq2.le)).trans
          (le_mul_of_one_le_right (by positivity) (hp _ hρ)))
    have hB : T ≤ (Q^2)^(n+1) * T := le_mul_of_one_le_left hT0 (one_le_pow₀ hq2.le)
    have hh := improve ha hu hQ hR hY hrec hB h ρ hρ hρ' hlarge
    rwa [pow_succ,mul_right_comm _ (Q^2) T,mul_div_cancel_right₀ _ (by positivity : Q^2 ≠ 0)] at hh

/-- The direct bound implies the profile used in the older far-field
integral estimate without any change of its scale parameters. -/
theorem relax (ha : 0 < α) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    Q ^ (10/α) * (1 + ρ * R ^ (-α)) ≤
      Q ^ (10 / α + 8 * count α) * (ρ ^ (α / 4) + ρ * R ^ (-α)) := by
  have hq := zero_le_one.trans hQ
  have hr := zero_le_one.trans hρ
  have hR0 := zero_le_one.trans hR
  exact mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hQ (le_add_of_nonneg_right (by positivity)))
    (add_le_add_left (Real.one_le_rpow hρ (by positivity)) _) (by positivity) (by positivity)

end Gsqg.Plane.Recovery.SpreadDirect
