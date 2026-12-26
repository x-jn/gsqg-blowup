module

public import Gsqg.ComparisonProfiles

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonProfiles

open Set MeasureTheory
open LevelGraph (shape bands)
open LevelVelocity (Gd)

section Graph
open VerticalJet AnalyticGraph StarProduct GraphIncrement

/-- The scalar graph in physical time. Only the prescribed potential
appears here. No identity about an additional velocity is assumed. -/
structure Late (P : Weighted.Front) (T τ α d : ℝ)
    (lam ν β : ℝ → ℝ) (Ψ : Path) (Z : LevelGraph.Point → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 Z (shape (Icc τ T) (bands P.ε))
  spectrum : ∃ (μ : Measure ℝ) (u : ℝ → ℝ → Jet (domain P.ε) 1),
    (∀ t ∈ Icc τ T, AEStronglyMeasurable (u t) μ) ∧
    (∀ t ∈ Icc τ T, mass μ 1 0 (lam t) (u t) ≤ ENNReal.ofReal (1/32)) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε, Z ((t,x),y) = (profile (synth μ (u t) x) y).re
  equation : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε,
    HasDerivWithinAt (fun s => Z ((s,x),y))
      (lam t * deriv (LevelGraph.bracket (Gd GevreyBump.ρ α d)
        (Weighted.p P) lam Z (ν t) (β t) (Ψ t) t y) x) (Icc τ T) t

end Graph

end Gsqg.Plane.RealStrip.ComparisonProfiles
