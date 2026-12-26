module

public import Gsqg.Plane.Recovery.CompareOffsetCutoff
public import Gsqg.Plane.Recovery.CompareCaps
public import Gsqg.ComparisonScales

/-!
# Absorbing the sampled derivative error at each generation

The same numerical bounds that pay for the strip comparison cover the
integrated derivative majorant. The estimates here require no further
choice of the first scale.
-/

@[expose] public section
noncomputable section

open Set Real
namespace Gsqg.Plane.Recovery.Offset

open Scales ComparisonScales MovingFrame
variable {α c γ K Cw C A b ν : ℝ} {n : ℕ}

/-- The vertical kernel cost already contains the singular factor 1/α.
The term involving 1/γ pays for the remaining power of the core radius. -/
theorem cutoffCost_le (hα : 0 < α) (h₁ : α < 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hK : 0 ≤ K)
    (hb : Bounds α c γ K Cw C A b n) :
    2 * cutoffCost α γ K ≤ Q b (n+1) := by
  have hp := sub_pos.mpr h₁
  have hpow := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 5/4) hp.le
  have hh : 4 * (1/α) ≤ 8 / (1-α) + 4 * (1 + 1/α) := by
    linarith [show 0 ≤ 8/(1-α) by positivity]
  have hcost : K * (8/α) ≤ cost α K := by
    unfold cost Gsqg.ComparisonFlux.stripConst
    rw [show K * (8/α) = 2 * (K * (4 * (1/α) * 1)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hh hpow zero_le_one (by positivity)) hK) two_pos.le
  have hgp : γ ^ (-α) ≤ γ⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hγ hγ' (by linarith)
  refine le_trans ?_ (hb.coeff.trans
    (Real.rpow_le_self_of_one_le (one_le_Q _ _) (by norm_num)))
  refine le_trans ?_ (le_add_of_nonneg_left (cost_nonneg hα h₁ hK))
  rw [cutoffCost,← mul_assoc K,div_eq_mul_inv (2:ℝ),mul_assoc (2:ℝ),mul_comm γ⁻¹]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hcost hgp (by positivity) (cost_nonneg hα h₁ hK)) two_pos.le

theorem cutoff_inside (hb : Bounds α c γ K Cw C A b n) :
    D α b n / (100 * depth b Cw n) ≤ D α b n / 2 :=
  div_le_div_of_nonneg_left (zero_le_one.trans hb.gap) two_pos (by linarith [hb.deep])

/-- With the frame speed bounded by twice the generation height the
cutoff part costs at most half of the available operator norm. -/
theorem charge_cutoff (hα : 0 < α) (h₁ : α < 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hK : 0 ≤ K) (hC : 1 ≤ C) (hCw : 0 ≤ Cw)
    (hb : Bounds α c γ K Cw C A b n)
    (hν : |ν| ≤ 2 * H b (n+1)) {X : Mat}
    (hX : ‖X‖ ≤ cutoffCost α γ K * exp (-depth b Cw n / 2)) :
    ‖ν • X‖ ≤ D α b n ^ (-α/2) / 2 := by
  have hh := (H_pos b (n+1)).le
  have hq : 12 ≤ (1-(0:ℝ)) * Q b (n+1) ^ 2 := by nlinarith [hb.large]
  have hc := CenterCell.absorb_prefactor (one_le_Q b (n+1))
    (cutoffCost_le hα h₁ hγ hγ' hK hb) hh hb.height (depth_lower hCw b n) zero_le_one hq
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul hν hX (norm_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc,mul_right_comm (2:ℝ)]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  have hs : √(L b n) ≤ L b n := by
    nlinarith [Real.sq_sqrt (by linarith [hb.initial] : 0 ≤ L b n),hb.initial]
  have hα₂ : α^2 ≤ 1 := by nlinarith
  have hroot := (mul_le_mul_of_nonneg_right hα₂ (Real.sqrt_nonneg (L b n))).trans
    (one_mul _ |>.trans_le hs)
  have hbig := mul_le_mul_of_nonneg_right hC (by linarith [hb.initial] : 0 ≤ L b n)
  rw [← Real.exp_add,D,← Real.exp_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hroot,hbig,hb.margin,hb.initial]

theorem cap_bound (hcaps : ComparisonData.Caps α b) (n : ℕ) :
    2 * D α b n ^ (-α/2) ≤ FirstStretch.error (L b (n+1)) / 2 := by
  rw [D,← Real.exp_mul,Real.sqrt_eq_rpow,
    show α / 100 * L b n ^ (1/2:ℝ) * (-α/2) =
      -(α^2/200) * L b n ^ (1/2:ℝ) by ring]
  exact hcaps n

end Gsqg.Plane.Recovery.Offset
