module

public import Gsqg.LateExteriorIdentity
public import Gsqg.Plane.RealStrip.LateSourceExterior.Base

@[expose] public section

/-!
# Exterior heights for real corrections

Only the correction row depends on the larger Banach space. Background
evaluation and inverse-clock restriction are unchanged.
-/
noncomputable section
namespace Gsqg.Plane.RealStrip.LateExteriorIdentity

open Weighted (Front both)
open LateSpace (Params)
open Gsqg.Plane.RealStrip.StripSourceTransfer (Span Coeff shift row)
export Gsqg.LateExteriorIdentity (extend clamp_val face slow)

variable {p : Params} {F : Front}

def displace (Z : Span p → Coeff F) (z : Correction.Space F p)
    (t : Span p) (r : ℝ) (y : both F) :=
  shift (F := F) (Z t) r (face y) + shift (F := F) (row z t) r (face y)

end Gsqg.Plane.RealStrip.LateExteriorIdentity
