module

public import Gsqg.LateContraction
public import Gsqg.StripTimes

@[expose] public section

/-!
# Comparing two selected corrections with the same clock

The late source loses one square root of the strip error on passing
from the graph weight to the second weight. We retain the original
mass budgets through the integrated linear estimate. This permits a
comparison at the exterior-free fixed point with just one application
of the contraction estimate, including the early polynomial loss.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip

open Set Filter MeasureTheory
open StripTimes (q q_pos q_ge_one nextScale epsilon)
open StripLinearLow (weight second tiny)
open StripLinearNorm (Bounds rhs loss st_linn)
open LateContraction (Cap Model Estimates Small cost ball)
open Weighted (Front both)
open VerticalJet (Jet)
open scoped ENNReal

set_option maxRecDepth 8000
set_option maxHeartbeats 650000

theorem epsilon_pos (l : ℝ) : 0 < epsilon l := Real.exp_pos _

/-- The factor in the second weight is exactly the square root of ε. -/
theorem epsilon_squared (l : ℝ) :
    epsilon l ^ 2 = tiny (nextScale l) * epsilon l ^ (3/2:ℝ) := by
  rw [StripLinearLow.tiny_eq_sqrt]
  change _ = Real.sqrt (epsilon l) * _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (epsilon_pos l)]
  norm_num

theorem late_weight (l T h r₀ ω t : ℝ) :
    epsilon l ^ 2 * weight T h r₀ ω t ≤
      second T h r₀ ω (tiny (nextScale l)) t * epsilon l ^ (3/2:ℝ) := by
  rw [epsilon_squared, mul_right_comm, second]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _))
    (Real.rpow_nonneg (epsilon_pos l).le _)

theorem late_divide {l T h r₀ ω t u v : ℝ} (hr : 0 < r₀) (hw : 0 < ω) (hv : 0 ≤ v)
    (hu : u ≤ epsilon l ^ 2 * weight T h r₀ ω t * v) :
    u / second T h r₀ ω (tiny (nextScale l)) t ≤ epsilon l ^ (3/2:ℝ) * v := by
  have hpos := StripLinearLow.weight_pos hr hw T h t
  have hδ : 0 < tiny (nextScale l) := Real.exp_pos _
  have hs : 0 < second T h r₀ ω (tiny (nextScale l)) t := by
    unfold second
    positivity
  apply (div_le_iff₀ hs).mpr
  exact (hu.trans (mul_le_mul_of_nonneg_right (late_weight l T h r₀ ω t) hv)).trans_eq
    (by ring)

section Selection

variable {E : Type*} [NormedAddCommGroup E] {F : Front}
  {Q μ L a T h r₀ ω C Z D b f c₀ A R S : ℝ} {n n₇ : ℕ} {ρ : ℝ → ℝ}
  {raw : E → ℝ → ℝ → Jet (both F) 1} {K K₀ : E → E}
  {v v₀ v₁ w : ℝ → ℝ}

/-- First moments of the two pieces can have arbitrary budgets. In a
comparison of the two exterior fields, replacing these by the ordinary
budgets in the existence argument would discard the desired smallness. -/
theorem rhs_bound (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hn : LateContraction.controls v v₀ v₁)
    (hj : Cap (fun k => v k + v₀ k + v₁ k) R) (hi : Cap w S) :
    rhs L μ Q n v v₀ v₁ w ≤ ENNReal.ofReal (R + Q^n * S) := by
  refine (hj.add (hi.scale (pow_nonneg hQ n))).mono
    (g := fun k => loss L μ |k| * v k + (L^37)⁻¹ * (v₀ k+v₁ k) + Q^n*w k) ?_
  filter_upwards [hn] with k hk
  refine add_le_add_left ?_ _
  rw [add_assoc (v k)]
  exact add_le_add
    (mul_le_of_le_one_left hk.1 ((LateContraction.loss_le hL μ _).trans
      (inv_le_one_of_one_le₀ hL)))
    (mul_le_of_le_one_left (add_nonneg hk.2.1 hk.2.2)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))

/-- Use the majorants of the source difference before taking the fixed
point. Both selectors act on exactly the same normed space. -/
theorem selected_difference (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hf : b ≤ f)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (ha : a ≤ 0) (hw : 0 < ω)
    (s : Small L Q A (cost C Z D b) n) {x y : E}
    (hx : ‖x‖ ≤ ball Q ∧ K x = x) (hy : ‖y‖ ≤ ball Q ∧ K₀ y = y) :
    let μ := (L^40)⁻¹
    let T := c₀*L/(f*μ)
    let r₀ := (L^78)⁻¹
    Model Q μ L a T h r₀ ω n₇ ρ raw →
    Estimates Q μ L a T h r₀ ω C Z D A n n₇ ρ raw K →
    Bounds Q μ L a T h r₀ ω C Z D n n₇ ρ (raw (K y-K₀ y)) v v₀ v₁ w →
    Cap (fun k => v k + v₀ k + v₁ k) R → Cap w S →
    ‖x-y‖ ≤ (4/3) * cost C Z D b * (R + Q^n * S) := by
  intro μ T r₀ m e B hj hi
  have hL := one_le_two.trans s.size
  have hQ := zero_lt_one.trans_le s.scale
  have hcst := LateContraction.cost_pos C Z D hb
  have hr := rhs_bound (μ := μ) (n := n) hL hQ.le
    (LateContraction.source_nonneg B) hj hi
  have hd : ‖K y-K₀ y‖ ≤ cost C Z D b * (R + Q^n * S) := by
    have hp : 0 ≤ cost C Z D b * (R + Q^n * S) :=
      mul_nonneg hcst.le (add_nonneg hj.nonneg (mul_nonneg (pow_nonneg hQ.le n) hi.nonneg))
    rw [← ENNReal.ofReal_le_ofReal_iff hp, ← m.norm, ENNReal.ofReal_mul hcst.le]
    exact (st_linn hL hb hf hc hZ s.scale ha hw B).trans (mul_le_mul_right hr _)
  have hk := (LateContraction.contraction hc hb hf hZ hA ha hw s m e).2 x y hx.1 hy.1
  have ht := norm_sub_le_norm_sub_add_norm_sub (K x) (K y) (K₀ y)
  rw [hx.2, hy.2] at ht
  rw [hx.2] at hk
  rw [hy.2] at hd
  linarith only [ht, hk, hd]

end Selection

/-- Fixed powers of Q and fixed constants fit in any positive power
gap of ε. The estimate precedes the choice of all four paths. -/
theorem absorb_power (K B : ℝ) {u v : ℝ} (h : v < u) :
    ∀ᶠ l : ℝ in atTop, K * q l ^ B * epsilon l ^ u ≤ epsilon l ^ v := by
  let N := (1+B)/(u-v)
  have huv := sub_pos.mpr h
  filter_upwards [StripTimes.tendsto_q.eventually_ge_atTop K,
    StripTimes.strip_comparisons (α := 1) (c₀ := 1) zero_lt_one zero_lt_one N 1]
    with l hk he
  have hε := epsilon_pos l
  have hq := q_pos l
  have hd : epsilon l ^ (u-v) ≤ q l ^ (-(1+B)) := by
    have hi := Real.rpow_le_rpow hε.le he.2.2.1 huv.le
    rwa [← Real.rpow_mul hq.le, neg_mul, show N * (u-v) = 1+B from
      div_mul_cancel₀ _ huv.ne'] at hi
  calc
    _ ≤ q l * q l ^ B * epsilon l ^ u := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk (Real.rpow_pos_of_pos hq _).le)
        (Real.rpow_pos_of_pos hε _).le
    _ = q l ^ (1+B) * (epsilon l ^ (u-v) * epsilon l ^ v) := by
      rw [Real.rpow_add hq, Real.rpow_one, ← Real.rpow_add hε, sub_add_cancel]
    _ ≤ q l ^ (1+B) * (q l ^ (-(1+B)) * epsilon l ^ v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd
        (Real.rpow_pos_of_pos hε _).le) (Real.rpow_pos_of_pos hq _).le
    _ = epsilon l ^ v := by
      rw [← mul_assoc, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Absorption with the two distinct powers and the exact early cost Qⁿ. -/
theorem center_budget (K B : ℝ) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, K * q l ^ B *
      (epsilon l ^ (3/2:ℝ) + q l ^ n * epsilon l ^ 2) ≤ epsilon l ^ (5/4:ℝ) := by
  filter_upwards [absorb_power (2*K) B (by norm_num : (5/4:ℝ) < 3/2),
    absorb_power (2*K) (B+n) (by norm_num : (5/4:ℝ) < 2)] with l hj hi
  rw [Real.rpow_add (q_pos l), Real.rpow_natCast, Real.rpow_two] at hi
  linarith only [hj,hi]

end Gsqg.Plane.RealStrip
