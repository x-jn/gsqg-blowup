module

public import Gsqg.LateParameters
public import Gsqg.Plane.RealStrip.Comparison

@[expose] public section

/-!
# Polynomial loss from the correction norm to the physical graph

The two vertical denominators retain their prescribed exponents.
Evaluating the existing slot estimate at the left endpoint of the
late window controls each ceiling by a power of the common scale Q.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateCenter

open Set Filter
open Weighted (Front)
open EvolutionFrozen (radius radius_pos)
open StripTimes (q q_pos epsilon)
open SourceCutoff (power)
open Gsqg.LateParameters (Prepared T)

set_option maxRecDepth 10000
set_option maxHeartbeats 650000

variable {F : Front} {α R l f Z C A b c₀ Λ B : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F} {n₆ n₇ : ℕ}

/-- A bound independent of both exterior paths, the frame and frequency. -/
theorem bot_le (r : Prepared ha h1 hf R l f Z C A b c₀ Λ B n₆ n₇)
    (j : WaveTrace.Strip (T l f c₀) (q l) Λ f) :
    LateSpace.bot (r.params j) ≤ 8 * q l ^ (n₆ + power n₇) := by
  let p := r.params j
  have hQ : 0 < p.Q := zero_lt_one.trans_le p.w.large
  have hr : p.r₀ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ r.large.one)
  have hrad : radius p.h p.r₀ (-p.T) ≤ p.r₀ := by
    simpa [radius] using p.w.rad (show -p.T ≤ 0 from neg_nonpos.mpr r.pos.le)
  have hω : p.ω ≤ p.Q ^ p.n₆ := by
    rw [p.w.endpoint]
    exact mul_le_of_le_one_right (by positivity) (hrad.trans hr)
  have hs : p.r₀+p.ω ≤ 2*p.Q^p.n₆ := by
    rw [two_mul]
    exact add_le_add (hr.trans (one_le_pow₀ p.w.large)) hω
  have h (i : Fin 2) : p.ceiling i ≤ 4 * p.Q ^ (p.n₆ + power p.n₇) := by
    have hslot : StripLinearLow.slot p.Q p.μ p.T p.h p.r₀ p.n₇ i.val (-p.T) ∈
        Icc 1 (2 * p.Q ^ power p.n₇) :=
      r.prices.slot_price (i := i.val) (by omega) le_rfl
    rw [StripLinearLow.slot, mul_div_cancel_right₀ _ (radius_pos p.w.amp _ _).ne'] at hslot
    unfold LateSpace.Params.ceiling
    refine (mul_le_mul hs hslot.2 (zero_le_one.trans hslot.1) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  exact (add_le_add (h 0) (h 1)).trans_eq (by
    change 4 * p.Q ^ (p.n₆ + power p.n₇) + 4 * p.Q ^ (p.n₆ + power p.n₇) =
      8 * p.Q ^ (p.n₆ + power p.n₇)
    ring)

/-- Split the final error between the slow graph and the actual norm
difference of the two corrections. Both exponents exceed 5/4. -/
theorem budget (C K B : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {a d : ℝ}, a ≤ 8 * q l ^ n → 0 ≤ d →
      d ≤ K * q l ^ B * epsilon l ^ (3/2:ℝ) →
      C * (epsilon l ^ 3 + a*d) ≤ epsilon l ^ (5/4:ℝ) := by
  filter_upwards [absorb_power (2*C) 0 (by norm_num : (5/4:ℝ) < 3),
    absorb_power (16*C*K) ((n:ℝ)+B) (by norm_num : (5/4:ℝ) < 3/2)] with l hs hz
  rw [Real.rpow_zero,mul_one,show (3:ℝ) = ((3:ℕ):ℝ) from by norm_num,
    Real.rpow_natCast] at hs
  rw [Real.rpow_add (q_pos l), Real.rpow_natCast] at hz
  intro a d ha hd h
  have hq := q_pos l
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul ha h hd (by positivity))) hC).trans ?_
  linarith only [hs,hz]

end Gsqg.Plane.RealStrip.LateCenter
