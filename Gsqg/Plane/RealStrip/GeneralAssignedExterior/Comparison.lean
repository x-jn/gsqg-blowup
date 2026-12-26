module

public import Gsqg.Plane.RealStrip.GeneralAssignedExterior
public import Gsqg.Plane.RealStrip.GeneralAssignedExterior.Scale
public import Gsqg.Plane.RealStrip.LateSourceMixed

@[expose] public section

/-! # Cost of the actual exterior composition on the real correction ball -/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralAssignedExterior

open Set
open scoped Gsqg.GraphFront
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.LateSourceLimit (SmallAt input)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralExteriorActual (localData initialSlow)
open Gsqg.Plane.RealStrip.GeneralScale (Data)
open Weighted (Front)

set_option maxRecDepth 16000
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 140000

variable {s : Params} {lo f U D V N R Z C' K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}

theorem compare
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : Datum s) (hd : 8 ≤ s.d)
    (hc : Comparison b.valid.alpha b.valid.upper F s.CV s.CM s.c₁ lo s.c₀ U V N n₆ n₇ s.l)
    (hsmall : ∀ z : Disc F (params A.scale.prepared w x),
      SmallAt (w.trace x) (assigned w y h x) (input z.val))
    (z : Correction.Space F (params A.scale.prepared w x)) (hz : ‖z‖ ≤ LateContraction.ball s.Q) :
    LateSourceMixed.Piece (params A.scale.prepared w x) (w.trace x).κ
      ((LateSourceBridge.fields A.scale.prepared (w.trace x) hd (assigned w y h x)).exterior z)
      (cost lo U V N * StripTimes.epsilon s.l ^ 2 * s.Q ^ SourceCutoff.power n₇) := by
  obtain ⟨_,_,_,hspec⟩ := hc
  obtain ⟨_,_,_,hΞ,_⟩ := A.exterior
  obtain ⟨_,_,hdr⟩ := residual_data A w y h x
  have hep := physical_eq A w y h x hd hsmall ⟨z,mem_closedBall_zero_iff.mpr hz⟩
  dsimp only at hep
  rw [hep]
  exact hspec hΞ (localData h b x) (p := params A.scale.prepared w x) rfl A.scale.frequency.2
    (GeneralTransport.matching A.scale.prepared w x)
    (Gsqg.LateClock.physical A.scale.prepared (w.trace x)) hdr z hz

end Gsqg.Plane.RealStrip.GeneralAssignedExterior
