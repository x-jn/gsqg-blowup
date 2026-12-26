module

public import Gsqg.LateShearProfiles
public import Gsqg.Plane.RealStrip.LateSpectralLimit.Space

@[expose] public section

/-! # Recovery of the real correction in the physical jet coordinates -/

noncomputable section
open Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateShearProfiles
open Weighted (Front)
open LateSpace (Params)
open SlowProjection (front)

export Gsqg.LateShearProfiles (row row_ae clamped leading tail lower slow)

variable {F : Front} {p : Params}

theorem correction (a : Correction.Space F p) :
    row F (LateSynthesis.U a) (LateSynthesis.integrable a) = LateSpectralLimit.embed a := by
  apply Lp.ext
  filter_upwards [row_ae F (LateSynthesis.U a) (LateSynthesis.integrable a),
    LateSpectralLimit.embed_ae a] with k hk hz
  refine ContinuousMap.ext fun t => ?_
  rw [hk,hz]
  exact (front F 1).symm_apply_apply _

end Gsqg.Plane.RealStrip.LateShearProfiles
