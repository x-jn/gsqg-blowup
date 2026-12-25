module

public import Gsqg.GeneralCoupling
public import Gsqg.GeneralEarlyModes
public import Gsqg.LateShearProfiles

@[expose] public section

/-!
# Physical quadratic source for the general strip

On the closed interval, recover the slow continuous density and the
actual two wave components from their path classes. The two slopes of the analytic
radius do not affect this identification of the underlying paths.
-/

noncomputable section
namespace Gsqg.GeneralQuadratic
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front)
open Mixed (mixed)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves params start start_nonpos)
open GeneralSlowPath (Family)
open GeneralCoupling (slow)
open ComparisonLateOn (Λ)
open LateShearProfiles (row clamped)
open LateExteriorBounds (sample)
open SourceShearWindows (inverseClock)
open SlowFixedContinuous (retime)
open StripWaveTail (coeff)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N R Z C' B K A lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo hi f}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

section Slab

variable {ha : 0 < s.α} {hu : s.α < 1}
    (r : LateParameters.Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (x : GeneralInputs.Datum s)

theorem inverse (t : Icc (params r w x).a 0) :
    ClockContinuity.inverse s.T rate b.joining x ((params r w x).clamp t) =
      TimeChange.physical (b.joining x) s.T (rate x) t := by
  change TimeChange.physical (b.joining x) s.T (rate x)
    (max ((params r w x).clamp t).val (params r w x).a) = _
  rw [clamped,max_eq_left t.property.1]

theorem path (p : GeneralSlow.Clock s.T) (t : Icc (params r w x).a 0) :
    SlowRetime.path b.coefficients.change (fun u => (b.join u).start.le) x
      ((params r w x).clamp t) =
      inverseClock (retime p) (b.joining x) (rate x) t := by
  let u : (retime p).I := SlowRetime.path b.coefficients.change
    (fun i => (b.join i).start.le) x ((params r w x).clamp t)
  have hu : u.val = TimeChange.physical (b.joining x) s.T (rate x) t :=
    inverse r w x t
  exact ((retime p).clamp_eq u).symm.trans (congrArg (retime p).clamp hu)

theorem slow_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x)
      (row F (y.fb x) (y.spectrum.represents.member x)) k t) =ᵐ[mixed] slow y x t := by
  change _ =ᵐ[mixed] Mixed.ofDensity (fun k =>
    SourceShearWindows.slowMap F (show 1 ≤ m+2 by omega)
      (SlowStrip.Scales.Symbol.raw (p := retime (y.p x)) (y.u x) k
        (inverseClock (retime (y.p x)) (b.joining x) (rate x) t)))
  rw [← path r w x (y.p x) t]
  exact LateShearProfiles.slow (p := params r w x) (F := F) (r := retime (y.p x))
    (show 1 ≤ m+2 by omega) (y.u x)
    (SlowRetime.path b.coefficients.change (fun i => (b.join i).start.le) x)
    (y.spectrum.represents.member x) t

theorem leading_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x)
      (row F (w.leading x) (w.leading_part.integrable x)) k t) =ᵐ[mixed]
      WaveVarying.modes (w.z x) t :=
  LateShearProfiles.leading (p := params r w x) (z := w.z) (start_nonpos b) x
    w.mode_continuous (w.leading_part.integrable x) rfl t

theorem tail_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x)
      (row F (w.tail x) (w.tail_part.integrable x)) k t) =ᵐ[mixed]
      StripWaveAssembly.mode s.L f (coeff w.tower) t :=
  LateShearProfiles.tail (p := params r w x) (start_nonpos b) x w.frozen.tail.major
    (w.tail_part.integrable x) rfl t

end Slab

end Gsqg.GeneralQuadratic
