module

public import Gsqg.LateSourceParts
public import Gsqg.Plane.RealStrip.SourceShearWindows

@[expose] public section

/-! # Shear delivery for real perturbations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceParts

open Weighted (Front both)
open LateSpace (Params J)
open Correction (Space raw)

open Gsqg.LateSourceAggregate (Residual Remainder)
open Gsqg.LateSourceParts (shear)
open Gsqg.SourceShearWindows (Profile row Whole resid)
open Gsqg.Plane.RealStrip.SourceShearWindows (Delivery diff)
open StripLinearLow (tiny)
open LateContraction (ball)

variable {F : Front} {p : Params}

theorem shear_delivery {b e : ℝ → ℝ} {u z Z : Profile F}
    (hd : p.δ = tiny p.L) (h : Delivery p e b u z Z) (lam : ℝ → ℝ) :
    (∃ B v j, Whole p (resid F b u z Z) B v j ∧ Residual p lam (row B)) ∧
    ∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q → ∃ B v j,
      Whole p (diff e b u z Z x y) B v j ∧ Remainder p lam (row B) ‖x-y‖ := by
  constructor
  · obtain ⟨B,v,j,H,_⟩ := h.1
    exact ⟨B,v,j,H.2.2.2.1,shear hd H lam⟩
  intro x y hx hy
  obtain ⟨B,v,j,H,_⟩ := h.2 x y hx hy
  exact ⟨B,v,j,H.2.2.2.1,shear hd H lam⟩

end Gsqg.Plane.RealStrip.LateSourceParts
