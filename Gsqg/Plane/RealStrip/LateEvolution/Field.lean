module

public import Gsqg.LateEvolution
public import Gsqg.Plane.RealStrip.LateCorrectionDerivative

@[expose] public section

/-! # The regular bracket remainder for a real correction

Subtract the two wave potentials and the finite linear response in
the physical variables. The inverse time is common to both brackets.
-/

noncomputable section
open Set
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateEvolution

open Weighted (Front both)
open LevelGraph (bracket)
open LevelVelocity (Gd)
open LateSpace (Params)
open Correction (Space)
open Gsqg.Plane.RealStrip.LateTime (ordinate)
open Gsqg.Plane.RealStrip.LateCorrectionDerivative (linear)
open TimeChange (physical)

export Gsqg.LateEvolution (balance wave)

variable {F : Front} {p : Params}

/-- The physical remainder after subtracting the slow potential,
the two wave potentials and the finite-cutoff response. -/
def field (α d a T : ℝ) (lam B ν phys β : ℝ → ℝ) (Ψ Ψ₀ : ℝ → Point → ℝ)
    (G Y V H : LevelGraph.Point → ℝ) (z : Space F p)
    (s : Icc p.a 0) (x : ℝ) (y : both F) :=
  let t := physical a T ν s
  (bracket (Gd GevreyBump.ρ α d) (Weighted.p F) phys G (ν t) (β t) (Ψ t) t y x -
    bracket (Gd GevreyBump.ρ α d) (Weighted.p F) phys Y (ν t) (β t) (Ψ₀ t) t y x) / ν t -
    V ((t,x),y) - H ((t,x),y) - (linear α d lam z s x y).re +
      B s * y * ordinate z s x y

end Gsqg.Plane.RealStrip.LateEvolution
