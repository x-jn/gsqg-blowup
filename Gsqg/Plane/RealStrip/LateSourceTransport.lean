module

public import Gsqg.Plane.RealStrip.LateSourceTransport.Profile
public import Gsqg.Plane.RealStrip.LateSourceTransport.Cutoff
public import Gsqg.Plane.RealStrip.LateSourcePhysical
public import Gsqg.Plane.RealStrip.LateSourcePartsShear

@[expose] public section

/-!
# Physical shear and linear wave estimates for the real remainder

Both corrections in the shear difference are arbitrary elements of
the real ball. The shear mismatch on the fundamental wave stays in
the first residual. The full cutoff discrepancy retains its scalar
term for every nonzero frequency.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceTransport
open Weighted (Front)
open Gsqg.LateSourceScale (Initial Change)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.Plane.RealStrip.LateSourceParts (shear_delivery)
open LateSpace (Params)
open Correction (Space)
open LateContraction (ball)
open Gsqg.SourceShearWindows (Profile resid)
open Gsqg.Plane.RealStrip.SourceShearWindows (Delivery diff)

set_option maxRecDepth 5500
set_option maxHeartbeats 680000

variable {F : Front} {p : Params} {lam e b B : ℝ → ℝ} {u z Z : Profile F}

theorem physical (ht : -p.T ∈ Icc p.a 0) (hd : p.δ = StripLinearLow.tiny p.L)
    (h : Delivery p e b u z Z) (lam : ℝ → ℝ) :
    Initial p lam (trace p (resid F b u z Z)) ∧
    ∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q →
      Change p lam (trace p (diff e b u z Z x y)) ‖x-y‖ := by
  obtain ⟨⟨_,_,_,h₀,h₁⟩,hD⟩ := shear_delivery hd h lam
  refine ⟨⟨_,realization ht h₀,h₁⟩,?_⟩
  intro x y hx hy
  obtain ⟨_,_,_,hf,hg⟩ := hD x y hx hy
  exact ⟨_,realization ht hf,hg⟩

/-- Combine the varying symbols with the shear mismatch on the
fundamental wave in the first residual. -/
theorem transport {r₁ r₃ : Gsqg.LateSourceScale.Field F p}
    (P : Potential F p)
    (ht : -p.T ∈ Icc p.a 0) (hd : p.δ = StripLinearLow.tiny p.L)
    (h : Delivery p (B-b) b u z Z)
    (hlin : P.linear = r₁ + r₃) (hshear : P.shear = full B b u z Z)
    (h₁ : Initial p lam (r₁ + mismatch p (B-b) z)) (h₃ : Initial p lam r₃) :
    Potential.Transport p lam P := by
  obtain ⟨h₂,hD⟩ := physical ht hd h lam
  constructor
  · refine ⟨_,_,_,?_,h₁,h₂,h₃⟩
    rw [hlin,hshear,base]
    abel
  intro x y hx hy
  rw [hshear,difference]
  exact hD x y hx hy

end Gsqg.Plane.RealStrip.LateSourceTransport
