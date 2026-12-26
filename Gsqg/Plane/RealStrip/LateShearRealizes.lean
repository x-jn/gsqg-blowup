module

public import Gsqg.LateShearRealizes
public import Gsqg.Plane.RealStrip.LateSpectralLimit.Space
public import Gsqg.Plane.RealStrip.SourceShearWindows

@[expose] public section

/-! # The real correction in the physical shear profile -/

noncomputable section
open Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateShearRealizes
open Weighted (Front)
open LateSpace (Params)
open LateExteriorBounds (sample)

export Gsqg.LateShearRealizes
  (project_realizes realizes profile value_profile profile_congr profile_fundamental
   profile_tail profile_slow)

variable {F : Front} (p : Params)

theorem profile_embed (a : Correction.Space F p) :
    profile p (LateSpectralLimit.embed a) = SourceShearWindows.graph a := by
  funext t
  apply profile_congr p (g := fun t k => Correction.raw a k t)
  filter_upwards [LateSpectralLimit.embed_ae a] with k hk
  simp only [sample,Correction.raw,hk]

end Gsqg.Plane.RealStrip.LateShearRealizes
