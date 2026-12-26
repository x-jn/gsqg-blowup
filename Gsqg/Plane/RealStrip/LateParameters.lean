module

public import Gsqg.LateParameters
public import Gsqg.Plane.RealStrip.Selection
public import Gsqg.Plane.RealStrip.LateTime

@[expose] public section

/-!
# Prepared strips for the real correction problem

The prepared scales and the terminal data are independent of exterior
symmetries. The source estimates on the real ball give the mixed
majorant used to differentiate the very same selected solution.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.LateParameters

open Weighted (Front)
open CriticalBand (Thin)
open StripTimes (nextScale q)
open StripLinearLow (tiny)
open StripWave (mu)
open WaveTrace (Strip)
open LateSpace (Params J)
open LateSelection (Source)
open Correction (Space raw rep Input Estimates)
open LateContraction (ball Resolves)
open Mixed (mixed)
open SourceCutoff (massCost)
open StripLinearSplit (SourceJets)
open Gsqg.LateParameters (integrable_price price_nonneg price_raise)
export Gsqg.LateParameters (h T amp omega fee Prepared prepare realized)

set_option maxRecDepth 4800
set_option maxHeartbeats 1300000

variable {F : Front} {α R x l Z C A b c₀ Λ B : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : Thin α F} {n₆ n₇ : ℕ}

section TimeBounds
variable {p : Params} {lam : ℝ → ℝ}

/-- The base estimate only controls the sum of the three late
coordinates. Use that sum to control each jet coordinate, so no
separate measurability of the individual price functions is needed. -/
theorem integrated {f : Space F p → Source F}
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) (e : Estimates p lam B f)
    {u : Space F p} (hu : ‖u‖ ≤ ball p.Q) :
    ∃ v₀ v₁ w : ℝ → ℝ, Integrable (massCost (fun k => v₀ k + v₁ k + w k)) mixed ∧
    ∀ᵐ k ∂mixed, k ≠ 0 → ∃ (v : ℝ) (V : ℝ → J F) (c : ℝ → ℂ),
      StripLinearLow.Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| v (w k) lam p.ρ V c ∧
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (v₀ k) (v₁ k) p.n₇ p.ρ V c ∧
      (f u k =ᵐ[volume.restrict (Icc p.a 0)] fun t => V t + GraphDuhamel.constant F (c t)) := by
  obtain ⟨N,z,v,a,b,w,hn,hb⟩ := e.zero
  obtain ⟨M,y,m,g,d,i,hm,hd⟩ := e.sub u 0 hu (Correction.zero_in_ball F p)
  have hs := hm.add hn hl
  rw [sub_add_cancel] at hs
  let j (k : ℝ) := g k + d k + (v k + a k + b k)
  refine ⟨j,j,i+w,?_,?_⟩
  · have hcap := hd.jets.add hb.late
    refine integrable_price ((hcap.add hcap).add (hd.early.add hb.early)) ?_
    filter_upwards [price_nonneg hm,price_nonneg hn] with k hk hk'
    rcases hk with ⟨_,hg,hd',hi⟩
    rcases hk' with ⟨hv,ha',hb',hw⟩
    simp only [j,Pi.add_apply]
    positivity
  filter_upwards [hs.bounds,hs.eq,price_nonneg hm,price_nonneg hn] with k hk he hp hp'
  intro hne
  obtain ⟨r,s⟩ := hk hne
  refine ⟨_,_,_,r,price_raise (p := p) s ?_ ?_,he hne⟩
  all_goals
    simp only [j,Pi.add_apply]
    linarith only [hp.2.1,hp.2.2.1,hp'.1,hp'.2.1,hp'.2.2.1]

end TimeBounds

namespace Prepared
export Gsqg.LateParameters.Prepared (params problem scale prices pos radius_lower nonneg)

variable (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
  (w : Strip (T x l c₀) (q x) Λ l)
variable {f : Space F (P.params w) → Source F}

/-- This is the actual signed kernel selector, including the two
endpoint branches. All source terms have already been combined when
checking conjugation in the two signed frequency halves. -/
theorem fixed (e : Estimates (P.params w) w.κ B f)
    (hi : ∀ u, ‖u‖ ≤ ball (q x) → Input (P.params w) (f u)) :
    ∃! z, ‖z‖ ≤ ball (q x) ∧ rep z =ᵐ[mixed] (P.problem w).result (f z) :=
  Correction.fixed (P.scale w) e P.budget hi P.small

/-- The same fixed point solves the frequency equations, including
at the exceptional frequencies carrying atoms. -/
theorem equation (e : Estimates (P.params w) w.κ B f)
    (hi : ∀ u, ‖u‖ ≤ ball (q x) → Input (P.params w) (f u)) :
    ∃ z, ‖z‖ ≤ ball (q x) ∧ rep z =ᵐ[mixed] (P.problem w).result (f z) ∧
      ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0,
        Resolves ha h1 hf w.data hk (mu (nextScale x)) (f z k) 0 (raw z k) := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := fixed P w e hi
  exact ⟨z,hz,he,Correction.resolves_rep (P.problem w)
    (Correction.regular (P.problem w) e z hz (hi z hz)) he⟩

/-- The same source bounds give a mixed-integrable majorant for
time differentiation. Continuity is tested only on the combined
source, where changes of representation at the join cancel. -/
theorem data (e : Estimates (P.params w) w.κ B f)
    (hi : ∀ u, ‖u‖ ≤ ball (q x) → Input (P.params w) (f u))
    (hc : ∀ u, ‖u‖ ≤ ball (q x) → ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (f u k) (Icc w.start 0)) :
    ∃ z, ‖z‖ ≤ ball (q x) ∧ rep z =ᵐ[mixed] (P.problem w).result (f z) ∧
      LateTime.Data ha h1 hf w.data (tiny (nextScale x)) z (f z) := by
  obtain ⟨z,hz,he,hs⟩ := equation P w e hi
  exact ⟨z,hz,he,hc z hz,hs,integrated (nonneg w) e hz⟩

end Prepared

end Gsqg.Plane.RealStrip.LateParameters
