module

public import Gsqg.LateShearProfiles
public import Gsqg.ComparisonForcingParts
public import Gsqg.LateSymbolLimit

@[expose] public section

/-!
# Actual spectra on the late clock for Lemma 5.8

Evaluate the three already constructed paths at every point of the
closed late interval. The regularized inverse clock and the original
physical inverse agree there, including the moving left endpoint.
-/

noncomputable section
namespace Gsqg.LateShearFamily

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front)
open Mixed (mixed)
open LateShearProfiles (row clamped)
open LateExteriorBounds (sample)
open ComparisonWaves (Waves)
open ComparisonForcingParts (Slow leading tail weighted nonpos leading_output tail_output)
open ComparisonLateOn (Λ strip params)
open ComparisonTerminalAssembly (start)
open StripSpace StripSource Outer FirstStretch Scales
open EarlyUniform (rate)
open SourceShear (shear)
open SourceShearWindows (inverseClock slowMap)
open ComparisonSpectral (Clock WeightedSpace)
open SlowFixedContinuous (retime)
open SlowStrip.Scales.Symbol (raw)

set_option maxRecDepth 16000
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}
  {R Z₀ C' A lo' B : ℝ}
  (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇)
  (w : Waves P he b U D V N) (x : a.enlarge.space)

def reference (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :=
  shear (b.joining x) (time (a.L 0)) (rate s x) (ComparisonClock.reference s x)

def actual (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :=
  shear (b.joining x) (time (a.L 0)) (rate s x) (TimeChange.transverse (s.frame x))

theorem background (t : Icc (params r w x).a 0) :
    LateSymbolLimit.background (strip w x) ((params r w x).clamp t) = reference b x t := by
  change (strip w x).B (max (params r w x).a ((params r w x).clamp t).val) = _
  rw [clamped,max_eq_right t.property.1]
  rfl

theorem inverse (t : Icc (params r w x).a 0) :
    ClockContinuity.inverse (time (a.L 0)) (rate s) b.joining x ((params r w x).clamp t) =
      TimeChange.physical (b.joining x) (time (a.L 0)) (rate s x) t := by
  change TimeChange.physical (b.joining x) (time (a.L 0)) (rate s x) (max ((params r w x).clamp t).val (params r w x).a) = _
  rw [clamped,max_eq_left t.property.1]

theorem transverse (t : Icc (params r w x).a 0) :
    ClockContinuity.ratio a.α (H (a.L 0) (n+1)) s.frame b.joining
      (fun y => TimeChange.transverse (s.frame y)) x ((params r w x).clamp t) = actual b x t := by
  change shear (b.joining x) (time (a.L 0)) (rate s x) (TimeChange.transverse (s.frame x))
    (max ((params r w x).clamp t).val (params r w x).a) = _
  rw [clamped,max_eq_left t.property.1]
  rfl

theorem path (R : Clock (time (a.L 0))) (t : Icc (params r w x).a 0) :
    SlowRetime.path b.coefficients.change (fun y => (b.join y).start.le) x ((params r w x).clamp t) =
      inverseClock (retime R) (b.joining x) (rate s x) t := by
  let u : (retime R).I := SlowRetime.path b.coefficients.change
    (fun y => (b.join y).start.le) x ((params r w x).clamp t)
  have hu : u.val = TimeChange.physical (b.joining x) (time (a.L 0)) (rate s x) t :=
    inverse r w x t
  exact ((retime R).clamp_eq u).symm.trans (congrArg (retime R).clamp hu)

theorem slow_coeff (hs : Slow (P := P) b Y (weighted Z u b)) (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x) (row P (weighted Z u b x) (hs.integrable x)) k t) =ᵐ[mixed]
      Mixed.ofDensity (fun k => slowMap P (show 1 ≤ m+2 by omega)
        (raw (p := retime (Z x)) (u x) k (inverseClock (retime (Z x))
          (b.joining x) (rate s x) t))) := by
  rw [← path r w x (Z x) t]
  exact LateShearProfiles.slow (p := params r w x) (F := P) (r := retime (Z x))
    (show 1 ≤ m+2 by omega) (u x)
    (SlowRetime.path b.coefficients.change (fun y => (b.join y).start.le) x)
    (hs.integrable x) t

theorem leading_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x) (row P (leading w x) ((leading_output w).integrable x)) k t) =ᵐ[mixed]
      WaveVarying.modes (w.z x) t :=
  LateShearProfiles.leading (p := params r w x) (z := w.z) (nonpos b) x
    (fun y => (w.mode y).continuous) ((leading_output w).integrable x) rfl t

theorem tail_coeff (t : Icc (params r w x).a 0) :
    (fun k => sample (params r w x) (row P (tail w x) ((tail_output w).integrable x)) k t) =ᵐ[mixed]
      StripWaveAssembly.mode (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower) t :=
  LateShearProfiles.tail (p := params r w x) (nonpos b) x w.frozen.tail.major
    ((tail_output w).integrable x) rfl t

end Gsqg.LateShearFamily
