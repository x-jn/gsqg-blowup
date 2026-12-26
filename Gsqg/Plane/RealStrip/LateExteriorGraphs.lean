module

public import Gsqg.LateExteriorGraphs
public import Gsqg.Plane.RealStrip.LateSynthesis

@[expose] public section

/-!
# Evaluating a real correction on the two exterior bands
-/
noncomputable section
namespace Gsqg.Plane.RealStrip.LateExteriorGraphs
open Weighted (Front both)
open StarProduct (synth)
open Mixed (mixed)
open GraphIncrement (profile)
open LateSpace (Params)
open Gsqg.StripSourceTransfer (Span)

export Gsqg.LateExteriorGraphs (read read_eq read_raw in_domain in_bands point_reindex)

variable {F : Front} {p : Params}

theorem correction (z : Correction.Space F p) (x : ℝ) (t : Span p) (y : both F) :
    read F x (p.clamp t) y ((LateSynthesis.integrable z).toL1 (LateSynthesis.U z)) =
      ((profile (synth mixed (LateSynthesis.row z t) x) y).re : ℂ) := by
  rw [read_raw]
  exact Complex.ext rfl (LateSynthesis.real_graph z t x y (in_domain y))

end Gsqg.Plane.RealStrip.LateExteriorGraphs
