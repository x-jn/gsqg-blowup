module

public import Gsqg.LateTailPiece
public import Gsqg.Plane.RealStrip.LateClock

@[expose] public section

/-! # The unchanged higher harmonics on the real strip -/

noncomputable section
open Set
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.Plane.RealStrip.LateTailPiece

open Weighted (Front)
open WaveHigh (Series)
open StripWave (mu)
open FirstScale (duration)
open StripTimes (q nextScale)
open TimeChange (clock)
open Gsqg.Plane.RealStrip.LateClock (Piece)

export Gsqg.LateTailPiece (Ready uniform entry_integrable entry_profile coefficient mass Small
  small curve potential velocity on_clock potential_deriv potential_diff derivative)

set_option maxRecDepth 12000

variable {α f N T τ l c₀ hi Λ K G : ℝ} {ha : 0 < α} {h1 : α < 1}
    {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {ν phys : ℝ → ℝ}

variable {g : WaveCone.Frozen F ha h1 f (mu (nextScale l)) K G (WaveAssembly.pair F ha h1 f)}
    {s : Series F he ha h1 f (mu (nextScale l)) hl (WaveAssembly.seed g 0)}
    {κ B : ℝ → ℝ}

theorem piece (h : StripWaveAssembly.Frozen s N) (hr : Ready ha h1 F l f)
    (hs : Small l c₀ hi Λ N) (hf : f ≤ hi)
    (w : EvolutionPhysical.Slab (clock T ν τ) (duration c₀ f (nextScale l))
      (q l) Λ f κ B)
    (c : TimeChange.Change τ T ν) (hc : ContinuousOn ν (Icc τ T)) (hτ : τ < T)
    (hp : ∀ t ∈ Icc τ T, phys t = κ (clock T ν t)) :
    Piece F τ T phys (curve s T ν) (velocity s T ν phys) (1/128) :=
  Piece.of_odd (Gsqg.LateTailPiece.piece h hr hs hf w c hc hτ hp)

end Gsqg.Plane.RealStrip.LateTailPiece
