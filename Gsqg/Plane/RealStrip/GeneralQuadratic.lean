module

public import Gsqg.GeneralQuadratic
public import Gsqg.Plane.RealStrip.GeneralSlowBridge
public import Gsqg.Plane.RealStrip.GeneralCoupling

@[expose] public section

/-!
# Sampling the three inputs of the quadratic source

The actual slow path is read on the inverse clock of the real datum.
The other two paths use exactly the original first harmonic and tail
on that clock.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralQuadratic
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front)
open Mixed (mixed)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralCoupling (slow)
open Gsqg.ComparisonLateOn (Λ)
open Gsqg.LateShearProfiles (row)
open Gsqg.LateExteriorBounds (sample)
open StripWaveTail (coeff)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N R Z C' B K A lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo hi f}
    {Y : Datum s → LevelGraph.Point → ℝ}

section Slab

variable {ha : 0 < s.α} {hu : s.α < 1}
    (r : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (x : Datum s)

theorem slow_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x)
      (row F (y.fb x) (y.spectrum.represents.member x)) k t) =ᵐ[mixed] slow y x t :=
  y.slow_coeff r w x t

theorem leading_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x)
      (row F (w.leading x) (w.leading_part.integrable x)) k t) =ᵐ[mixed]
      WaveVarying.modes (w.z x) t :=
  Gsqg.GeneralQuadratic.leading_coeff r w.original (x.base b.valid) t

theorem tail_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x)
      (row F (w.tail x) (w.tail_part.integrable x)) k t) =ᵐ[mixed]
      StripWaveAssembly.mode s.L f (coeff w.tower) t :=
  Gsqg.GeneralQuadratic.tail_coeff r w.original (x.base b.valid) t

end Slab

end Gsqg.Plane.RealStrip.GeneralQuadratic
