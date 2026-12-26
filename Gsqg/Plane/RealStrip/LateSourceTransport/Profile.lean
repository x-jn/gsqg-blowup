module

public import Gsqg.LateSourceTransport
public import Gsqg.Plane.RealStrip.SourceShearWindows

@[expose] public section

/-! # The shear potential and its difference on real corrections -/

noncomputable section
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceTransport
open Weighted (Front)
open LateSpace (Params)
open Correction (Space)
open VerticalJet (coord)
open Gsqg.SourceShearWindows (Profile resid)
open Gsqg.Plane.RealStrip.SourceShearWindows (diff graph)

export Gsqg.LateSourceTransport (trace realization mismatch axis Shear shear_atTop)

set_option maxRecDepth 5500
set_option maxHeartbeats 680000

variable {F : Front} {p : Params}

def full (B b : ℝ → ℝ) (u z Z : Profile F) (a : Space F p) : Gsqg.LateSourceScale.Field F p :=
  fun t x y => (B t : ℂ) * (y : ℂ) * (trace p z t x y + trace p (graph a) t x y) -
    (b t : ℂ)/2 * (((y:ℂ) + (trace p u t x y + trace p z t x y + trace p Z t x y +
      trace p (graph a) t x y))^2 - ((y:ℂ) + trace p u t x y)^2)

theorem graph_zero : graph (0 : Space F p) = 0 := by
  simpa only [sub_self] using SourceShearWindows.graph_sub (0 : Space F p) 0

theorem base (p : Params) (B b : ℝ → ℝ) (u z Z : Profile F) :
    full B b u z Z (0 : Space F p) =
      mismatch p (B-b) z + trace p (resid F b u z Z) := by
  funext t x y
  simp only [full,trace,mismatch,graph_zero,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
    VerticalJet.coordCLM_apply,resid,SourceShear.residual_eq,axis,map_add,map_zero,
    add_apply,Complex.ofReal_sub]
  ring

theorem difference (B b : ℝ → ℝ) (u z Z : Profile F) (a c : Space F p) :
    full B b u z Z a - full B b u z Z c =
      trace p (diff (B-b) b u z Z a c) := by
  funext t x y
  have h := SourceShear.difference_eq (B-b) b (GraphFront.axis F 1) u (z+Z)
    (graph a) (graph c) t x y
  change full B b u z Z a t x y - full B b u z Z c t x y =
    coord _ 1 0 ((SourceShear.fourth (B-b) (GraphFront.axis F 1) (graph a-graph c) +
      SourceShear.fifth b u (z+Z) (graph a) (graph c) (graph a-graph c)) t x) y
  rw [h]
  simp only [full,trace,VerticalJet.coordCLM_apply,axis,Pi.add_apply,Pi.sub_apply,
    map_add,add_apply,Complex.ofReal_sub]
  ring

end Gsqg.Plane.RealStrip.LateSourceTransport
