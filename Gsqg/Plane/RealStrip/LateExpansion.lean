module

public import Gsqg.LateExpansion
public import Gsqg.Plane.RealStrip.LateEvolution.Field

@[expose] public section

/-!
# Combining the finite physical potentials on the real strip

The two mass estimates and the mixed expansion use only reality.
The remaining identity includes the enlarged correction in the
linear response and the shear term.
-/

noncomputable section
open Set
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateExpansion

open Weighted (Front both)
open LevelGraph (graphOp)
open LevelVelocity (Gd)
open GevreyBump (ρ)
open LateSpace (Params)
open Correction (Space)
open Gsqg.Plane.RealStrip.LateEvolution (field)

export Gsqg.LateExpansion (small Inverse first higher expand first_add difference)

set_option maxRecDepth 9000
set_option maxHeartbeats 700000

variable {F : Front} {p : Params} {α d a T : ℝ} {lam B ν phys β : ℝ → ℝ}
    {Ψ Ψ₀ : ℝ → Point → ℝ} {G Y V H : LevelGraph.Point → ℝ} {z : Space F p}

/-- Pointwise addition after taking the real part. The leading
symbol carries the shear, whereas the tail symbol is frozen. -/
theorem combine {s : Icc p.a 0} {x t e : ℝ} {y : both F}
    {D₁ D₂ F₁ F₂ : ℂ} {lin quad shear ext : ℂ}
    (ht : TimeChange.physical a T ν s = t) (hv : ν t ≠ 0)
    (hl : lin.re = (D₁.re - V ((t,x),y) - B s * y * e) + D₂.re - F₁.re)
    (hh : H ((t,x),y) = F₁.re + F₂.re)
    (hq : quad.re = graphOp (Gd ρ α d) (Weighted.p F) phys G t x y -
      graphOp (Gd ρ α d) (Weighted.p F) phys Y t x y - D₁.re - D₂.re -
      (LateCorrectionDerivative.linear α d lam z s x y).re - F₂.re)
    (hb : shear.re = B s * y * (e + LateTime.ordinate z s x y) -
      (β t / ν t)/2 * ((y + G ((t,x),y))^2 - (y + Y ((t,x),y))^2))
    (hp : ext.re = (Ψ t (x / phys t, y + G ((t,x),y)) -
      Ψ₀ t (x / phys t, y + Y ((t,x),y))) / ν t) :
    (lin + quad + shear + ext).re = field α d a T lam B ν phys β Ψ Ψ₀ G Y V H z s x y := by
  simp only [Complex.add_re,hl,hq,hb,hp,field,ht,LevelGraph.bracket,hh]
  field_simp
  ring

end Gsqg.Plane.RealStrip.LateExpansion
