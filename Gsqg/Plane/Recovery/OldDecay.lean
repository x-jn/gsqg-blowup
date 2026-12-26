module

public import Gsqg.Plane.Recovery.OldKernel
public import Gsqg.OldStrips

@[expose] public section

/-!
# A uniform majorant for all derivatives of the centered field

A plateau for the Euclidean radius of size 2r leaves an open neighborhood
of the product-norm closed ball of size r. There the defect is separated
from the observation point by at least one eighth of the source radius.
-/

noncomputable section

open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old
open HeatAnalytic OldStrips

variable {r α C : ℝ} {f : Field} {x z : Point}

def zone (r : ℝ) := ball (0:Point) (7*r/6)

theorem zone_open (r : ℝ) : IsOpen (zone r) := isOpen_ball

theorem zone_mem (hr : 0 < r) (hx : ‖x‖ ≤ r) : x ∈ zone r :=
  mem_ball_zero_iff.mpr (by linarith)

theorem zone_far (hp : ∀ z, Kernel.radius z < 2*r → f z = 1)
    (hz : f z - 1 ≠ 0) : 4*r/3 ≤ ‖z‖ := by
  have h : 2*r ≤ Kernel.radius z :=
    le_of_not_gt fun h => hz (sub_eq_zero.mpr (hp z h))
  linarith [radius_le z]

theorem zone_dist (hx : x ∈ zone r) (hz : 4*r/3 ≤ ‖z‖) : ‖z‖ / 8 ≤ ‖x-z‖ := by
  have hh := mem_ball_zero_iff.mp hx
  linarith [norm_sub_norm_le z x, norm_sub_rev x z]

theorem zone_smooth (hr : 0 < r) (hp : ∀ z, Kernel.radius z < 2*r → f z = 1)
    (x : Point) (hx : x ∈ zone r) (z : Point) (hz : f z - 1 ≠ 0) :
    ContDiffAt ℝ ∞ (plane α) (x-z) := by
  have h := zone_far hp hz
  exact plane_smooth α (norm_pos_iff.mp (by linarith [zone_dist hx h]))

/-- This is integrable uniformly in the strip being transported. -/
def tail (α r C : ℝ) (n : ℕ) (z : Point) : ℝ :=
  analytic C n * (r^n)⁻¹ * Kernel.tail α r z

theorem tail_integrable (ha : 0 < α) (hr : 0 < r) (C : ℝ) (n : ℕ) :
    Integrable (tail α r C n) :=
  (Kernel.tail_integral ha hr).1.const_mul _

theorem tail_value (ha : 0 < α) (hr : 0 < r) (C : ℝ) (n : ℕ) :
    ∫ z, tail α r C n z = analytic C n * (r^n)⁻¹ * (8/α) * r ^ (-α) := by
  unfold tail
  rw [integral_const_mul, (Kernel.tail_integral ha hr).2, ← mul_assoc]

private theorem decay (ha : 0 < α) (hu : α < 1)
    (hC : 0 < C) (hk : ∀ y : Point, y ≠ 0 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (plane α) y‖ ≤ C^(n+1) * n.factorial *
        Kernel.radius y ^ (-1-α-n))
    (hr : 0 < r) (hx : x ∈ zone r) (hz : 4*r/3 ≤ ‖z‖) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (plane α) (x-z)‖ ≤ tail α r (32*C) n z := by
  have hrz : r < ‖z‖ := by linarith
  have hd := zone_dist hx hz
  have hne : x-z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hp := hr.trans hrz
  have hg : ‖z‖ / 8 ≤ Kernel.radius (x-z) := hd.trans (Kernel.norm_le_radius _)
  have hm : Kernel.radius (x-z) ^ (-1-α-((n+1:ℕ):ℝ)) ≤
      (32:ℝ)^(n+2) * (r^n)⁻¹ * Kernel.tail α r z := by
    rw [Kernel.tail, indicator_of_mem (show ‖z‖ ∈ Ioi r from hrz)]
    push_cast
    have hpow : (8:ℝ)^(2+α) ≤ 512 := by
      apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
        (by linarith : 2+α ≤ 3)).trans
      norm_num
    calc
      _ ≤ (‖z‖ / 8) ^ (-1-α-(n+1:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hg (by linarith)
      _ = (8:ℝ)^(2+α) * 8^n * (‖z‖^n)⁻¹ * ‖z‖ ^ (-2-α) := by
        rw [show (-1-α-(n+1:ℝ)) = (-2-α) + -(n:ℝ) by ring,
          Real.rpow_add (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
          Real.div_rpow hp.le (by norm_num), show -2-α = -(2+α) by ring,
          Real.rpow_neg hp.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8), div_pow,
          inv_div, div_eq_mul_inv, inv_inv]
        ring
      _ ≤ _ := by
        have h8 : (8:ℝ)^(2+α) * 8^n ≤ 32^(n+2) := by
          rw [pow_add,mul_comm ((32:ℝ)^n)]
          exact mul_le_mul (hpow.trans (by norm_num))
            (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h8
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hrz.le n))
          (by positivity) (by positivity)) (by positivity)
  refine (hk _ hne _).trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_)
  rw [tail, analytic, mul_pow]
  ring

theorem majorant (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {f : Field}, 0 < r →
      (∀ z, f z ∈ Icc (0:ℝ) 1) → (∀ z, Kernel.radius z < 2*r → f z = 1) →
      ∀ n : ℕ, ∀ x ∈ zone r, ∀ z,
        ‖f z - 1‖ * ‖iteratedFDeriv ℝ (n+1) (plane α) (x-z)‖ ≤ tail α r C n z := by
  obtain ⟨C,hC,hk⟩ := plane_bounds ha hu
  refine ⟨32*C, by positivity, ?_⟩
  intro r f hr hb hp n x hx z
  by_cases hz : f z - 1 = 0
  · rw [hz,norm_zero,zero_mul,tail,analytic]
    exact mul_nonneg (by positivity) (Kernel.tail_nonneg _ _ _)
  have hb' : ‖f z - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hb z).1], by linarith [(hb z).2]⟩
  exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans
    (decay ha hu hC hk hr hx (zone_far hp hz) n)

end Gsqg.Plane.Recovery.Old
