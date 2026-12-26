module

public import Gsqg.Plane.RealStrip.LateSourceExterior
public import Gsqg.Plane.RealStrip.LateSourceExteriorData
public import Gsqg.Plane.RealStrip.LateSpectralLimit.Space

@[expose] public section

/-!
# Restricting the physical exterior identity to the real correction ball

The source at zero and both points of a correction difference lie in
the same closed ball. Values chosen outside the ball are immaterial.
-/
noncomputable section
open Set
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.ComparisonSolved

open Weighted (Front)
open LateSpace (Params)
open LateContraction (ball)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)

theorem exterior_on_ball {F : Front} {p : Params} {lam : ℝ → ℝ}
    {R S : Potential F p} (h : Potential.Exterior p lam S)
    (he : ∀ z : Disc F p, R.exterior z.val = S.exterior z.val) :
    Potential.Exterior p lam R := by
  have e (z : Correction.Space F p) (hz : ‖z‖ ≤ ball p.Q) :
      R.exterior z = S.exterior z := he ⟨z,mem_closedBall_zero_iff.mpr hz⟩
  constructor
  · have hz : ‖(0 : Correction.Space F p)‖ ≤ ball p.Q := by
      rw [norm_zero,ball]
      exact Real.rpow_nonneg (zero_le_one.trans p.w.large) _
    rw [e 0 hz]
    exact h.wave
  · intro u v hu hv
    rw [e u hu,e v hv]
    exact h.difference u v hu hv

end Gsqg.Plane.RealStrip.ComparisonSolved
