module

public import Gsqg.CompactEmbedding
public import Gsqg.OperatorBound
public import Gsqg.LocalTheory
public import Gsqg.OuterContradiction
public import Gsqg.StripMap
public import TauCeti.Analysis.Convex.SchauderFixedPoint

@[expose] public section

/-!
# Application of Schauder to the actual space in §6

The fixed point is asserted only for supplied strip outputs. A separate
estimate must force growth at such a fixed point, for the true transported
profiles. This file does not construct the analytic outputs.
-/

noncomputable section
namespace Gsqg.Outer

open Set StripSpace StripSpace.Parameters StripMap Function

local instance : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc

theorem schauder : CompactEmbedding.CompactConvexFixedPoint Model :=
  fun _ hc hv hn f => TauCeti.schauderFixedPoint_compactConvex hc hv hn f

theorem strip_fixed_point {b : Parameters} (hne : b.space.Nonempty)
    (f : C(b.space,b.space)) : ∃ x, IsFixedPt f x :=
  b.fixedPoint_of_schauder schauder hne f

variable {a : Parameters} {c D T : ℝ}

theorem fixed_outputs (hd : StripData.Conclusions a.enlarge)
    (hr : Ready a c D) (o : Outputs a c D) :
    ∃ x : a.enlarge.space, IsFixedPt (o.selfmap hr) x ∧
      profile x 0 = o.first x ∧
      (∀ n z, z ∈ cell → profile x (n+1) z = o.later x n z) ∧
      ∀ n, a.amplitude x (n+1) = imageAmplitude a n (o.stretch x n) := by
  obtain ⟨x,hx⟩ := strip_fixed_point hd.nonempty ⟨o.selfmap hr, o.continuous hr⟩
  exact ⟨x,hx,o.fixed_data hr hx⟩

/-- A family of smooth active solutions and passive strips cannot exhibit
(ou:big). The operator constant is constructed for the actual multiplier. -/
theorem excludes_growth {b : Parameters} (hα : 0 < b.α) (h1 : b.α < 1)
    (hc : 0 < b.c) (hL : 1 < b.L 0) (hstep : ∀ n, b.L (n+1) = b.L n ^ (5/4 : ℝ))
    {x : b.space} {θ : Path} {u : Velocity} {q : ℕ → Path}
    (h : Solves b.α (b.series univ x) T θ u) (hq : Passives b x T u q)
    {k : ℝ} (hk : 0 < k) :
    ¬∀ n : ℕ, k * Scales.H (b.L 0) n ≤
      ‖fderiv ℝ (Synthesis.velocity b.α (terminal b x T q (Finset.range (n+1)))) 0‖ := by
  obtain ⟨C,hC,hb⟩ := HeatBound.operator_bound hα h1
  exact no_growth h hq hc hL hstep h1 hC hb hk

/-- The last reduction uses the self-map and the real gradient lower
bound at its fixed points only under the universal survival supposition.
The existential conclusion is extracted after that supposition is refuted. -/
theorem witness_of_fixed_point_growth (hd : StripData.Conclusions a.enlarge)
    (hr : Ready a c D) (hα : 0 < a.α) (h1 : a.α < 1)
    (hc : 0 < a.c) (hL : 1 < a.L 0) (hstep : ∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ))
    (hT : 0 < T)
    (produce : (∀ x : a.enlarge.space, ExistsThrough a.α (a.enlarge.series univ x) T) →
      ∃ o : Outputs a c D, ∀ x : a.enlarge.space, IsFixedPt (o.selfmap hr) x →
        ∃ (θ : Path) (u : Velocity) (q : ℕ → Path) (k : ℝ),
          Solves a.α (a.enlarge.series univ x) T θ u ∧ Passives a.enlarge x T u q ∧
          0 < k ∧ ∀ n : ℕ, k * Scales.H (a.L 0) n ≤
            ‖fderiv ℝ (Synthesis.velocity a.α
              (terminal a.enlarge x T q (Finset.range (n+1)))) 0‖) :
    ∃ x : a.enlarge.space, ∃ t : ℝ, t ≤ T ∧
      BlowupAt a.α t (fun z => a.enlarge.series univ x z - mean (a.enlarge.series univ x)) := by
  apply hd.same_witness (LocalTheory.local_theory hα h1) hT
  intro survive
  obtain ⟨o,ho⟩ := produce survive
  obtain ⟨x,hx,_⟩ := fixed_outputs hd hr o
  obtain ⟨θ,u,q,k,h,hq,hk,grow⟩ := ho x hx
  exact excludes_growth (b := a.enlarge) hα h1 hc hL hstep h hq hk grow

end Gsqg.Outer
