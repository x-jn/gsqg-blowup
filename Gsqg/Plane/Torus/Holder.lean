module

public import Gsqg.Plane.Torus.ChartData

/-!
# Subcritical Hölder control on periodic lifts

Measure physical distance in the Euclidean metric on the universal cover.
The estimate applies also to pairs separated by the boundary of a cell.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Real Topology

namespace Gsqg.Plane.Torus

open Local

variable {α β ε δ S N B : ℝ} {q : Data}

theorem inner_oscillation (hb : 0 < B) (hβ : 0 < β) (hu : β < 1)
    (hS : 0 < S) (hd : 0 < δ) (hr : δ*S < 1)
    (hs : ∀ y : E, S < ‖y‖ → q y = 0)
    (hj : ∀ i : ℕ, i ≤ 2 → SchwartzMap.seminorm ℝ 0 i q ≤ B) (x y : E) :
    ‖lift δ q (δ • L.symm y) - lift δ q (δ • L.symm x)‖ ≤ (2*B) * ‖y-x‖ ^ β := by
  have hz (z : Point) : ‖lift δ q z‖ ≤ B := by
    rw [lift_apply]
    exact (SchwartzMap.norm_le_seminorm ℝ q _).trans (hj 0 (by decide))
  rcases le_total 1 ‖y-x‖ with hl|hl
  · have hp : 1 ≤ ‖y-x‖ ^ β := Real.one_le_rpow hl hβ.le
    refine (norm_sub_le _ _).trans ((add_le_add (hz _) (hz _)).trans ?_)
    nlinarith
  have hD (z : E) : ‖fderiv ℝ (q : E → ℝ) z‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using
      (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ q 1 z).trans (hj 1 (by decide))
  have hp : ‖y-x‖ ≤ ‖y-x‖ ^ β := by
    rcases (norm_nonneg (y-x)).eq_or_lt with hh|hh
    · rw [← hh, Real.zero_rpow hβ.ne']
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hl hu.le
  exact (lift_inner_lip hS hd hr hs hD y x).trans
    (mul_le_mul (by linarith) hp (norm_nonneg _) (by positivity))

theorem oscillation_small (hu : α < 1) (hβ : 0 < β) (hl : β < α)
    (hN : 0 < N) (hS : 0 < S) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ → δ*S < 1 → ∀ q : Data,
      (∀ y : E, S < ‖y‖ → q y = 0) →
      (∀ i : ℕ, i ≤ 2 → SchwartzMap.seminorm ℝ 0 i q ≤ B) →
      Oscillation β ε ((N * δ^α) • lift δ q) := by
  have hp := sub_pos.mpr hl
  have ht : Tendsto (fun δ : ℝ => N * δ ^ (α-β) * (2*B)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', mul_zero, zero_mul] using
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.const_mul N).mul_const (2*B)
  filter_upwards [(ht.eventually_lt_const he).filter_mono nhdsWithin_le_nhds] with δ hδ
  intro hd hr q hs hj x y
  have hA : 0 < N * δ^α := by positivity
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg hA.le]
  have h := inner_oscillation hB hβ (hl.trans hu) hS hd hr hs hj
    (δ⁻¹ • L x) (δ⁻¹ • L y)
  simp only [map_smul L.symm,L.symm_apply_apply,smul_inv_smul₀ hd.ne'] at h
  refine (mul_le_mul_of_nonneg_left h hA.le).trans ?_
  rw [← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,
    Real.mul_rpow (inv_pos.mpr hd).le (norm_nonneg _), Real.inv_rpow hd.le]
  have hle := mul_le_mul_of_nonneg_right hδ.le (Real.rpow_nonneg (norm_nonneg (L (y-x))) β)
  rw [Real.rpow_sub hd] at hle
  convert hle using 1
  ring

end Gsqg.Plane.Torus
