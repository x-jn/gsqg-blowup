module

public import Gsqg.Plane.RealStrip.LateCenterVelocity
public import Gsqg.Plane.RealStrip.LateCenterGraph
public import Gsqg.Plane.RealStrip.LateCenterBudget

@[expose] public section

/-!
# Centre estimate on the late interval

The selected comparison solution lies in the image of the original
symmetric correction space. Its velocity is zero at the reference
centre. The velocity difference is estimated with the common time
change and the common horizontal argument of the two graphs.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateCenter

open Set Filter
open Weighted (Front)
open LevelGraph (bands)
open LevelVelocity (slice Kd)
open Gsqg.ComparisonGeneral (scalar)
open Gsqg.ComparisonLateOn (Λ)
open Gsqg.LateParameters (Prepared)
open GeneralInputs (Params)
open RealStrip.GeneralClock (Clock)
open RealStrip.GeneralWaves (Waves graph params decomposition)
open StripTimes (epsilon q)
open GevreyBump (ρ)
open TimeChange (freq)

set_option maxRecDepth 18000
set_option maxHeartbeats 1100000

variable {α : ℝ}

/-- The uniform threshold precedes the choice of clock, family,
terminal order and exterior fields. -/
theorem estimate (F : Front) (hα : 0 < α) (ha : α < 1) (K B : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params} {he : F.ε ≤ 1/10}
      {lo hi f U D V N R Z C A b₀ B₀ : ℝ} {b : Clock s lo hi f}
      {hf : CriticalBand.Thin s.α F}
      (r : Prepared b.valid.alpha b.valid.upper hf R s.l f Z C A b₀ s.c₀ (Λ s.α) B₀ n₆ n₇)
      (w : Waves F he b U D V N) (Y : Datum s → Triple → ℝ)
      (z : GeneralWaves.Correction r w), s.α = α → s.l = l →
      (∀ i, LevelGraph.Admissible F.ε (Icc (b.joining i) s.T) (Weighted.p F) (graph w Y z i)) →
      ∀ i : Datum s, let i₀ := ofSymmetric (i.base b.valid)
      let z₀ : Correction.Space F (params r w i) := z i₀
      Y i₀ = 0 → (∀ t : s.I, ∀ x, ∀ y ∈ bands F.ε, |Y i ((t,x),y)| ≤ epsilon s.l ^ 3) →
      ∀ u : LateSpace.Space F (params r w i), Correction.embed u = z i₀ →
      ‖z i - z₀‖ ≤ K * q s.l ^ B * epsilon s.l ^ (3/2:ℝ) →
      ∀ t ∈ Icc (b.joining i) s.T,
        ‖Kd ρ s.α s.d (slice (scalar F i.frame f (graph w Y z i)) t) 0‖ ≤
          epsilon s.l ^ (5/4:ℝ) := by
  obtain ⟨L,hL,hv⟩ := velocity_difference F hα ha
  filter_upwards [budget L K B hL (n₆ + SourceCutoff.power n₇)] with l hcost
  intro s he lo hi f U D V N R Z C A b₀ B₀ b hf r w Y z ea el adm i i₀ z₀ h₀ hY u hu hz t ht
  subst α l
  let J := Icc (b.joining i) s.T
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (b.join i).stop
  have hsub : J ⊆ s.I := Icc_subset_Icc (b.mem i).1 le_rfl
  have hfreq := (LevelVelocity.frequency i.frame (i.continuous b.valid)
    b.valid.time b.pos hsub).1
  have hbase : LevelGraph.Admissible F.ε J (Weighted.p F) (graph w Y z i₀) := adm i₀
  have hzero : Kd ρ s.α s.d (slice (scalar F i.frame f (graph w Y z i₀)) t) 0 = 0 := by
    refine velocity_zero (lam := freq f s.T i.frame.g) hbase hJ ht ?_
    intro x y hy
    rw [graph,graph,h₀,← hu]
    exact decomposition_odd w i u ht x hy
  let p := params r w i
  let δ := epsilon s.l ^ 3 + LateSpace.bot p * ‖z i - z₀‖
  have hδ : 0 ≤ δ := add_nonneg (pow_nonneg (epsilon_pos _).le _)
    (mul_nonneg (LateSpace.bot_pos _).le (norm_nonneg _))
  have hd (x : ℝ) (y : ℝ) (hy : y ∈ bands F.ε) :
      dist (graph w Y z i ((t,x),y)) (graph w Y z i₀ ((t,x),y)) ≤ δ := by
    rw [graph,graph,h₀]
    exact decomposition_difference w i (Y i) (z i) z₀ t x hy (hY ⟨t,hsub ht⟩ x y hy)
  have h := hv (adm i) hbase hJ ht hfreq s.d_pos hδ hd 0
  unfold scalar at hzero ⊢
  rw [hzero, sub_zero] at h
  exact h.trans (hcost (bot_le r (w.trace i)) (norm_nonneg _) hz)

end Gsqg.Plane.RealStrip.LateCenter
