module

public import Gsqg.Plane.RealStrip.LateSourceAssembly
public import Gsqg.Plane.RealStrip.LateSourceRealizes
public import Gsqg.Plane.RealStrip.LateSourceLimit

@[expose] public section

/-!
# Using the physical estimates in the continuous family

The coefficient assembled by the four Fourier constructions is fixed
before any of the selections. The identities for the physical potential
permit the separate source estimates to use other representatives.
-/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceBridge
open Weighted (Front)
open Correction (Space)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Ambient Frame Disc)
open Gsqg.LateParameters (Prepared)
open StripTimes (q)
open Gsqg.LateSourceAggregate (Remainder)
open Gsqg.Plane.RealStrip.LateSourceParts (discrepancy)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.Plane.RealStrip.LateSourceAssembly (Symmetric Bounds)
open Gsqg.Plane.RealStrip.LateSourceRealizes (potential realizes_disc)
open Gsqg.LateSourceLimit (Background SmallAt AnalyticAt residue)
open Gsqg.Plane.RealStrip.LateSourceLimit (input)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {α d R x l Z C A b c₀ Λ B K H ρ : ℝ}
    {n₆ n₇ : ℕ} {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
    (w : Frame x l c₀ Λ) (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    (h : Background (q x) F)

abbrev fields := potential (P.params w) ha h1 hd w h

abbrev path (z : Space F (P.params w)) : Ambient F (P.params w) :=
  residue he ha h1 hd w h (input z)

theorem actual (hK : 0 ≤ K) (hB : B = K+2)
    (hr : Gsqg.LateSynthesis.radiusOK (P.params w) ρ)
    (ah : AnalyticAt ρ H h)
    (hs : ∀ u : Disc F (P.params w), SmallAt w h (input u.val))
    (hq : Potential.Quadratic (P.params w) w.κ K (fields P w hd h))
    (ht : Potential.Transport (P.params w) w.κ (fields P w hd h))
    (hext : Potential.Exterior (P.params w) w.κ (fields P w hd h))
    (h₂ : ∀ u v : Space F (P.params w), Remainder (P.params w) w.κ
      (discrepancy ha h1 hd w.κ u - discrepancy ha h1 hd w.κ v) ‖u-v‖)
    (hsym : ∀ u : Disc F (P.params w),
      Symmetric (P.params w) ((fields P w hd h).total u.val)) :
    Bounds ha h1 hd w.κ B (fields P w hd h) (path P w he hd h) := by
  refine RealStrip.LateSourceAssembly.bounds hd _ _ (Prepared.nonneg w) hK hB hq ht hext h₂ ?_ ?_
  · intro z hz
    let u : Disc F (P.params w) := ⟨z,mem_closedBall_zero_iff.mpr hz⟩
    exact realizes_disc (P.params w) he ha h1 hd w h u hr ah (hs u)
  exact fun z hz => hsym ⟨z,mem_closedBall_zero_iff.mpr hz⟩

end Gsqg.Plane.RealStrip.LateSourceBridge
