module

public import Gsqg.Plane.Core.History
public import Gsqg.OldStrips

/-!
# Spatial growth and summation for the rate estimate

Outside the plateau a Hölder increment gives a linear estimate at the
cost of a negative power of the radius. Inside, a bound for the first
spatial derivative gives the same estimate. The two geometric sums have
orders one and two respectively.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set Metric Scales
open scoped ContDiff

variable {α C r b : ℝ} {z : Point}

/-- Convert the Hölder bound to linear growth outside the indicated radius. -/
theorem holder_linear (ha : 0 < α) (hr : 0 < r) (hz : r ≤ Kernel.radius z) :
    ‖z‖ ^ (1-α) ≤ (1/2 : ℝ) ^ (-α) * r ^ (-α) * ‖z‖ := by
  have h : (1/2 : ℝ) * r ≤ ‖z‖ := by linarith only [hr, hz, OldStrips.radius_le z]
  have hp : 0 < (1/2 : ℝ) * r := by positivity
  rw [show 1-α = -α+1 by ring, Real.rpow_add_one (hp.trans_le h).ne',
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) hr.le]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hp h (neg_nonpos.mpr ha.le)) (norm_nonneg _)

/-- An estimate for increments on the whole plane from two local estimates. -/
theorem wave_increment {v : Point → Point} {D : ℝ}
    (ha : 0 < α) (hr : 0 < r) (hC : 0 ≤ C)
    (hs : ContDiff ℝ ∞ v)
    (hd : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 1 v x‖ ≤ D * r ^ (-α))
    (hi : ∀ x, ‖v x - v 0‖ ≤ C * ‖x‖ ^ (1-α)) (z : Point) :
    ‖v z - v 0‖ ≤ max D (C * (1/2 : ℝ) ^ (-α)) * r ^ (-α) * ‖z‖ := by
  rcases le_total ‖z‖ r with hz|hz
  · have h (x : Point) (hx : x ∈ closedBall (0:Point) r) : ‖fderiv ℝ v x‖ ≤ D * r ^ (-α) := by
      rw [← norm_iteratedFDeriv_one]
      exact hd x (mem_closedBall_zero_iff.mp hx)
    have hb := (convex_closedBall (0 : Point) r).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hs.differentiable (by simp) x) h (mem_closedBall_self hr.le)
      (mem_closedBall_zero_iff.mpr hz)
    rw [sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _))
  · refine (hi z).trans ((mul_le_mul_of_nonneg_left
      (holder_linear ha hr (hz.trans (Kernel.norm_le_radius z))) hC).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _)

/-- Sum estimates at geometric scales for either velocities or matrices. -/
theorem scale_sum {E : Type*} [NormedAddCommGroup E] {g : ℕ → E}
    (hb : 0 < b) (hlog : 8 ≤ Real.log b) {n k : ℕ} (hk : 1 ≤ k)
    (hC : 0 ≤ C) (hg : ∀ i ≤ n, ‖g i‖ ≤ C * H b i ^ k) :
    ‖∑ i ∈ Finset.range (n+1), g i‖ ≤ 2 * C * H b n ^ k := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), C * H b i ^ k :=
      Finset.sum_le_sum fun i hi => hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = C * (∑ i ∈ Finset.range (n+1), H b i ^ k) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 * H b n ^ k) :=
      mul_le_mul_of_nonneg_left (sum_H_pow hlog hb hk n) hC
    _ = _ := by ring

end Gsqg.Plane.Recovery.Time
