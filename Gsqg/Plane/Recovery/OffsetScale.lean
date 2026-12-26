module

public import Gsqg.ComparisonScales
public import Gsqg.StripTimes

/-!
# A single scale threshold for the displaced strip comparison

The registration error, the escaping mass and the initial comparison
loss all have a common threshold in the preceding scale. The two
coefficients involving H are controlled by the remaining power 2/9 of Q.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Offset

open Real Filter Scales

private theorem preceding {γ c : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ l : ℝ in atTop, StripTimes.epsilon l ≤ γ/16 ∧
      2 + √l ≤ c/2 * l ∧ 3 + log (StripTimes.q l) + √l ≤ l := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).eventually_ge_atTop (-log (γ/16)),
    StripTimes.log_losses 2 0 1 (by norm_num : (0:ℝ) < 1)
      (by norm_num : (1:ℝ)/2 < 1) (by positivity : 0 < c/2),
    StripTimes.log_losses 3 1 1 (by norm_num : (0:ℝ) < 1)
      (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (0:ℝ) < 1)] with l hl he ht hi
  refine ⟨?_, ?_, ?_⟩
  · rw [StripTimes.epsilon_eq hl, ← Real.le_log_iff_exp_le (by positivity : 0 < γ/16)]
    exact neg_le.mp he
  · simpa only [zero_mul,add_zero,one_mul,Real.rpow_one,Real.sqrt_eq_rpow] using ht
  · simpa only [one_mul,Real.rpow_one,Real.sqrt_eq_rpow] using hi

private theorem factor {α : ℝ} (ha : 0 < α) (hu : α < 1) (b : ℝ) (n : ℕ) :
    1 + 2 * D α b n ≤ exp (2 + √(L b n)) := by
  have h : 1 ≤ D α b n := Real.one_le_exp (by positivity)
  have h' : D α b n ≤ exp (√(L b n)) := Real.exp_le_exp.mpr
    (mul_le_of_le_one_left (sqrt_nonneg _) (by linarith))
  rw [Real.exp_add]
  exact (show 1 + 2 * D α b n ≤ 3 * D α b n by linarith only [h]).trans
    (mul_le_mul (by linarith only [Real.add_one_le_exp 2]) h'
      (zero_le_one.trans h) (exp_pos _).le)

private theorem coefficient {b C : ℝ} {n : ℕ}
    (hb : 0 < b) (hC : C ≤ Q b (n+1) ^ (2/9 : ℝ)) :
    C * H b (n+1) ≤ Q b (n+1) ^ (3:ℝ) := by
  have hp := Q_pos b (n+1)
  refine (mul_le_mul hC (H_bound hb _) (H_pos _ _).le (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp]
  norm_num

/-- All estimates are uniform in the strip index and the compact coordinates. -/
theorem scale_bounds {α γ c Cw : ℝ} (ha : 0 < α) (hu : α < 1) (hc : 0 < c)
    (hγ : 0 < γ) (hCw : 2 ≤ Cw) (B : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      let D := Scales.D α b n
      let E := ComparisonScales.depth b Cw n
      let H := Scales.H b (n+1)
      let Q := Scales.Q b (n+1)
      1 ≤ b^40 ∧ 1 ≤ H ∧ StripTimes.epsilon (Scales.L b n) ≤ γ/16 ∧
      (1+2*D) * Real.exp (-(c/2) * Scales.L b (n+1)) ≤ 1 ∧
      (1+b^40) * (1+2*D) ≤ Real.exp (E/2) ∧
      5*(B*H)*Q^Cw ≤ Q^(Cw+3) ∧ 2*(B*H) ≤ γ*Q^(Cw+3) := by
  have hw : 0 ≤ Cw := by linarith
  filter_upwards [eventually_ge_atTop 1, all_strips (preceding hc hγ),
    ComparisonScales.depth_budget hw 1, transport_scales (max (5*B) (2*B/γ))]
      with b hb hs hm ht n
  have hb' := zero_lt_one.trans_le hb
  have hl := L_pos hb' n
  have hq := Q_pos b (n+1)
  have hq1 := one_le_Q b (n+1)
  obtain ⟨he, hc', hi⟩ := hs n
  change 3 + log (Q b (n+1)) + √(L b n) ≤ L b n at hi
  obtain ⟨_, _, htime, hbound⟩ := ht n
  have hf := factor ha hu b n
  refine ⟨one_le_pow₀ hb, one_le_H _ _, he, ?_, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hf (exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith only [hc', mul_le_mul_of_nonneg_left (L_le_succ hb n) (half_pos hc).le]
  · have ht' : 1 + b^40 ≤ exp (1 + log (Q b (n+1))) := by
      rw [Real.exp_add, Real.exp_log hq]
      refine (show 1+b^40 ≤ 2 * Q b (n+1) by linarith only [hq1, htime]).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) hq.le
    have hd : 0 < D α b n := exp_pos _
    refine (mul_le_mul ht' hf (by positivity) (exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hi, hm n, hl]
  · rw [← mul_assoc 5 B, Real.rpow_add hq, mul_comm (Q b (n+1) ^ Cw)]
    exact mul_le_mul_of_nonneg_right (coefficient hb' ((le_max_left _ _).trans hbound))
      (Real.rpow_nonneg hq.le _)
  · have hh := coefficient hb' ((le_max_right _ _).trans hbound)
    rw [div_mul_eq_mul_div] at hh
    rw [← mul_assoc 2 B, mul_comm γ]
    exact ((div_le_iff₀ hγ).mp hh).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) hγ.le)

end Gsqg.Plane.Recovery.Offset
