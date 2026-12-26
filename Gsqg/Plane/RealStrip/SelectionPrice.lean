module

public import Gsqg.Plane.RealStrip.Selection
public import Gsqg.Plane.RealStrip.Comparison

@[expose] public section

/-! # Comparing two selections at one fixed clock -/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal Topology

namespace Gsqg.Plane.RealStrip.Correction

open Weighted (Front both)
open Mixed (mixed)
open LateSpace (Params J ae_neg)
open GraphNegative (jet)
open LateSelection (Problem Scale Source slices)
open LateSourceAggregate (Price)
open LateContraction (Small Cap)
open LateSelection.Scale (price powerCost)
open LateContraction (readPath Resolves ball Base Difference energy)

set_option maxHeartbeats 850000
set_option maxRecDepth 9000

variable {F : Front} {p : Params} {N : Source F} {B : ℝ} {f : Space F p → Source F}
  {S : Problem F p} {Z C A b c₀ R I : ℝ}
  (d : Scale S Z C A b c₀)
  (e : Estimates p S.lam B f)
  (hB : 0 ≤ B)
  (h : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u))
  (small : Small p.L p.Q B (Scale.cost S A C Z b) (powerCost S))

include d e hB h small

theorem lift_map :
    ∃ K : Space F p → Space F p,
      (∀ u, ‖u‖ ≤ ball p.Q → rep (K u) =ᵐ[mixed] S.result (f u)) ∧
      LateContraction.Estimates p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω
        (StripLinearHigh.coeff A C) Z (price S A b) B (powerCost S) p.n₇ p.ρ raw K := by
  have ht := d.duration
  rw [d.stretch] at ht
  have sel := selected d e h
  have hl : ∀ u, ∃ z, ‖u‖ ≤ ball p.Q → rep z =ᵐ[mixed] S.result (f u) := by
    intro u
    by_cases hu : ‖u‖ ≤ ball p.Q
    · obtain ⟨z,hz⟩ := sel.lift d.time d.low d.lower d.rate hB d.mu ht d.initial small.size u hu
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hu' => (hu hu').elim⟩
  choose K hk using hl
  exact ⟨K,hk,sel.induced hk⟩

theorem comparison {x y : Space F p}
    (hx : ‖x‖ ≤ ball p.Q ∧ rep x =ᵐ[mixed] S.result (f x))
    (hy : ‖y‖ ≤ ball p.Q ∧ rep y =ᵐ[mixed] S.result N)
    (hN : Regular p N) (hp : Price p S.lam (f y-N) R I) :
    ‖x-y‖ ≤ (4/3) * Scale.cost S A C Z b * ((R+R+R) + p.Q^(powerCost S)*I) := by
  obtain ⟨K,hk,hest⟩ := lift_map d e hB h small
  have hfx : K x = x := rep_inj ((hk _ hx.1).trans hx.2.symm)
  obtain ⟨_,_,v,v₀,v₁,w,hs,hv,h₀,h₁,hw⟩ := hp
  have hy' := regular S e y hy.1 (h y hy.1)
  have hd := Scale.split_integrable (S := S) hs.bounds hs.eq
  have hr : raw (K y-y) =ᵐ[mixed] readPath (S.result (f y)-S.result N) := by
    filter_upwards [rep_sub (K y) y, hk _ hy.1, hy.2] with k hsub h₁ h₂
    funext t
    rw [raw,hsub,h₁,h₂,readPath,Pi.sub_apply]
  have hz : (S.result (f y)-S.result N) 0 = 0 := by
    rw [Pi.sub_apply,S.zero,S.zero,sub_zero]
  have hre : ∀ᵐ k ∂mixed, k ≠ 0 → (f y-N) (-k) =ᵐ[volume.restrict (Icc p.a 0)]
      fun t => jet (both F) 1 ((f y-N) k t) := by
    filter_upwards [hy'.real,hN.real] with k hr hn
    intro hk
    filter_upwards [hr hk,hn hk] with t h₁ h₂
    simp only [Pi.sub_apply,h₁,h₂,map_sub]
  have hbnd := transport hr (d.resolved hz hs.zero hs.bounds hs.eq hd hre (result_sub S hy' hN))
  have m := model F p
  have ht := d.duration
  rw [d.stretch] at ht
  rw [ht,d.mu,d.initial] at m hest hbnd
  exact RealStrip.selected_difference (K := K) (K₀ := fun _ => y)
    (x := x) (y := y) d.time d.low d.lower d.rate hB p.ha.2 p.w.omega small
    ⟨hx.1,hfx⟩ ⟨hy.1,rfl⟩ m hest hbnd
    (((Cap.of_mass hv).add (Cap.of_mass h₀)).add (Cap.of_mass h₁)) (Cap.of_mass hw)

theorem comparison_symmetric {x : Space F p} {y : LateSpace.Space F p}
    (hx : ‖x‖ ≤ ball p.Q ∧ rep x =ᵐ[mixed] S.result (f x))
    (hy : ‖y‖ ≤ ball p.Q ∧ LateSpace.rep y =ᵐ[mixed] S.result N)
    (hN : LateSelection.Regular p N) (hp : Price p S.lam (f (embed y)-N) R I) :
    ‖x-embed y‖ ≤ (4/3) * Scale.cost S A C Z b * ((R+R+R) + p.Q^(powerCost S)*I) :=
  comparison d e hB h small hx ⟨hy.1,(rep_embed y).trans hy.2⟩ (Regular.of_symmetric hN) hp

end Gsqg.Plane.RealStrip.Correction
