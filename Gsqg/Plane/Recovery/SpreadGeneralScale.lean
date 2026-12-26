module

public import Gsqg.Scales

/-!
# Uniform scale comparisons for translated far fields

A unit displacement fits inside the cutoff. The speed of an entire
younger tail can be paid for with half of the relative mass exponent.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Gsqg.Plane.Recovery.Offset

theorem eventually_unit_cutoff {α : ℝ} (ha : 0 < α) (CM : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      1 ≤ Scales.D α b n / (100 * Scales.Q b (n+1)^CM) := by
  filter_upwards [Scales.Q_le_D ha zero_lt_one (CM+1),Scales.transport_scales 100]
    with b hD ht n
  have hp := Scales.Q_pos b (n+1)
  have hq : 100 ≤ Scales.Q b (n+1) :=
    (ht n).2.2.2.trans (Real.rpow_le_self_of_one_le (Scales.one_le_Q _ _) (by norm_num))
  have h := hD n
  rw [Real.rpow_add_one hp.ne',Real.rpow_one] at h
  rw [le_div_iff₀ (by positivity),one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans h

theorem eventually_late_gain {α c : ℝ} (ha : 0 < α) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      exp (-(α*c/2/2) * Scales.L b (n+1)) * (2 * Scales.H b (n+1)) ≤
        exp (-(α*c/8) * Scales.L b (n+1)) := by
  have hη : 0 < α*c/8 := by positivity
  filter_upwards [Scales.all_strips
    (Scales.Q_subpower (N := 4) hη (by norm_num : (0:ℝ) < 5/4)),
    Scales.transport_scales 0,eventually_ge_atTop 1] with b hpow htime hb n
  have hq : 2 ≤ Scales.Q b (n+1) :=
    (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]).trans (htime n).1
  have hH : 2 * Scales.H b (n+1) ≤ exp (α*c/8 * Scales.L b (n+1)) := by
    calc
      _ ≤ Scales.Q b (n+1) * Scales.Q b (n+1)^3 :=
        mul_le_mul hq (Scales.interface_bounds hb n).2.2.1
          (Scales.H_pos _ _).le (Scales.Q_pos _ _).le
      _ = Scales.Q b (n+1)^4 := (pow_succ' _ 3).symm
      _ ≤ _ := by
        have hh : Scales.Q b (n+1) ^ (4:ℝ) ≤ exp (α*c/8 * Scales.L b (n+1)) := hpow n
        norm_num at hh
        exact hh
  refine (mul_le_mul_of_nonneg_left hH (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Gsqg.Plane.Recovery.Offset
