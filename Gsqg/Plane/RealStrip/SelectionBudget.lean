module

public import Gsqg.LateParameters
public import Gsqg.Plane.RealStrip.SelectionPrice
public import Gsqg.Plane.RealStrip.SelectionShadow

@[expose] public section

/-! # The common comparison constant on a prepared strip -/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.Correction

open Weighted (Front)
open Mixed (mixed)
open LateSelection (Source)
open LateContraction (ball)
open Gsqg.LateParameters (Prepared fee T)
open StripTimes (q epsilon q_pos q_ge_one)

set_option maxRecDepth 12000
set_option maxHeartbeats 950000

private theorem combine {l K : ℝ} (hl : 1 ≤ l) (hk : 0 ≤ K) (n m : ℕ) :
    let R := q l ^ n * epsilon l ^ (3/2:ℝ)
    let I := q l ^ n * epsilon l ^ 2
    (4/3) * K * ((R+R+R) + q l ^ m * I) ≤
      (16/3 * K) * q l ^ ((n+m : ℕ) : ℝ) * epsilon l ^ (3/2:ℝ) := by
  intro R I
  have hq := q_pos l
  have hε := epsilon_pos l
  have hε' : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (Real.rpow_nonneg (zero_le_one.trans hl) _) _))
  have hie : I ≤ R := by
    dsimp only [I,R]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num)
  have hR : 0 ≤ R := by unfold R; positivity
  have hr : R ≤ q l ^ m * R := le_mul_of_one_le_left hR (one_le_pow₀ (q_ge_one _))
  have hi : q l ^ m * I ≤ q l ^ m * R := mul_le_mul_of_nonneg_left hie (pow_nonneg hq.le _)
  calc
    _ ≤ (4/3) * K * (4 * (q l^m * R)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr,hi]) (by positivity)
    _ = _ := by
      rw [Real.rpow_natCast,pow_add]
      unfold R
      ring

variable {F : Front} {α R l f Z C A b c₀ Λ B : ℝ} {n₆ n₇ : ℕ}
    {ha : 0 < α} {h₁ : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h₁ hf R l f Z C A b c₀ Λ B n₆ n₇)
    (w : WaveTrace.Strip (T l f c₀) (q l) Λ f)

abbrev degree (α Λ : ℝ) (n₆ n : ℕ) : ℝ := ((n + StripLinearHigh.exponent α Λ n₆ : ℕ) : ℝ)

abbrev coefficient (F : Front) (ha : 0 < α) (h₁ : α < 1) (A Z C b : ℝ) : ℝ :=
  16/3 * fee F ha h₁ A Z C b

/-- Both equations use exactly the same two-ended graph selector. The
loss of a half power on the terminal window is charged before summation. -/
theorem on_prepared {g h : Space F (P.params w) → Source F} {x y : Space F (P.params w)}
    (eg : Estimates (P.params w) w.κ B g) (eh : Estimates (P.params w) w.κ B h)
    (ig : ∀ u, ‖u‖ ≤ ball (q l) → Input (P.params w) (g u))
    (ih : ∀ u, ‖u‖ ≤ ball (q l) → Input (P.params w) (h u))
    (hx : ‖x‖ ≤ ball (q l) ∧ rep x =ᵐ[mixed] (P.problem w).result (g x))
    (hy : ‖y‖ ≤ ball (q l) ∧ rep y =ᵐ[mixed] (P.problem w).result (h y))
    (n : ℕ) (hp : LateSourceAggregate.Price (P.params w) w.κ (g y - h y)
      (q l ^ n * epsilon l ^ (3/2:ℝ)) (q l ^ n * epsilon l ^ 2)) :
    ‖x-y‖ ≤ coefficient F ha h₁ A Z C b * q l ^ degree α Λ n₆ n *
      epsilon l ^ (3/2:ℝ) := by
  have hr := regular (P.problem w) eh y hy.1 (ih y hy.1)
  have hc : 0 ≤ fee F ha h₁ A Z C b := (LateContraction.cost_pos _ _ _ P.low).le
  exact (comparison (P.scale w) eg P.budget ig P.small hx hy hr hp).trans
    (combine P.previous hc n (StripLinearHigh.exponent α Λ n₆))

end Gsqg.Plane.RealStrip.Correction
