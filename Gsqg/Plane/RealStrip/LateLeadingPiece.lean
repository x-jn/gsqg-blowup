module

public import Gsqg.LateLeadingPiece
public import Gsqg.Plane.RealStrip.LateClock

@[expose] public section

/-! # The signed fundamental modes on the real strip -/

noncomputable section
open Set
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.Plane.RealStrip.LateLeadingPiece

open Weighted (Front)
open GraphContinuity (Space)
open TimeChange (clock Change)
open Mixed (mixed)

export Gsqg.LateLeadingPiece (curve symbol potential velocity potential_real potential_diff
  pair_deriv pair_second on_clock symbol_even potential_even derivative jet_smooth smooth
  modesAt modes_integrable synthesis mass_at Small uniform spectral linear_mirror linear_zero
  potential_synth)

set_option maxRecDepth 12000

variable {F : Front} {α a τ T f Q S Λ L D : ℝ}
    {ha : 0 < α} {h1 : α < 1} {lam B ν phys : ℝ → ℝ} {z : ℝ → Space F 1}

theorem piece {x₀ v : Space F 1} {X : ℝ → Weighted.Pair F}
    (w : EvolutionPhysical.Slab a S Q Λ f lam B)
    (hz : WaveVarying.Graph F ha h1 D Q L S a f lam B x₀ v X z)
    (c : Change τ T ν) (hc : ContinuousOn ν (Icc τ T))
    (hs : a = clock T ν τ) (hl : ∀ t ∈ Icc τ T, phys t = lam (clock T ν t))
    (hm : ∀ s ∈ Icc a 0, AnalyticGraph.mass mixed 1 0 (lam s) (modesAt z s)
      ≤ ENNReal.ofReal (1/128)) :
    LateClock.Piece F τ T phys (curve z T ν) (velocity z α lam B T ν) (1/128) :=
  LateClock.Piece.of_odd (Gsqg.LateLeadingPiece.piece w hz c hc hs hl hm)

end Gsqg.Plane.RealStrip.LateLeadingPiece
