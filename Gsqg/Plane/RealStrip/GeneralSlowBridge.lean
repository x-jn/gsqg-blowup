module

public import Gsqg.Plane.RealStrip.GeneralSlowPath
public import Gsqg.Plane.RealStrip.GeneralEarlyModes
public import Gsqg.LateShearProfiles
public import Gsqg.SourceCouplingSlow

@[expose] public section

/-!
# Identifying the slow summand in the late source

The early input and the late slow force come from one physical solution.
The coefficient read by the late solver is the first jet of that
solution after removal of the analytic weight. Its integer atoms vanish.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSlowPath

open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open SlowFixedContinuous (retime)
open StripTimes (epsilon)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves start params)
open Mixed (mixed)
open SlowRetime (path)
open LateShearProfiles (row clamped)
open LateExteriorBounds (sample)
open SourceShearWindows (inverseClock)
open ComparisonLateOn (Λ)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {P : Front} {m : ℕ} {s : Params} {lo hi f K : ℝ}
  {b : Clock s lo hi f} {Y : Datum s → LevelGraph.Point → ℝ}

namespace Family
variable (w : Family P m K b Y)
include w

theorem modes : GeneralWaves.Spectral b Y w.fb :=
  GeneralWaves.Spectral.of_represents w.spectrum.represents w.spectrum.left w.spectrum.primed

theorem extended : Gsqg.LateSpectralLimit.Output (start b) w.fb :=
  ⟨w.spectrum.represents.member,w.spectrum.left,fun u x => w.spectrum.primed x u⟩

/-- Reindexing the zero slow path onto both bands preserves its zero value. -/
theorem row_base (x : Datum s) (hs : GeneralInputs.Valid s)
    (hi : Integrable (w.fb (ofSymmetric (x.base hs))) mixed) :
    row P (w.fb (ofSymmetric (x.base hs))) hi = 0 := by
  rw [row,w.fb_base_toL1 x hs hi,map_zero]

theorem piece (x : Datum s) (hl : epsilon s.l ^ 3 ≤ 1/128) :
    LateClock.Piece P (b.joining x) s.T (lam f x) (Y x)
      (LateSlowPiece.force P s.α s.d (lam f x) (rate x)
        (TimeChange.transverse x.frame) (Y x) (LateSlowPiece.stream s.M x.p)) (1/128) :=
  (w.selection x).piece hl

theorem inverse (x : Datum s) (t : EarlySpectral.Scale s.Q)
    (ht : start b x ≤ t.val) :
    path b.coefficients.change (fun y => (b.join y).start.le) x t =
      inverseClock (retime (w.p x)) (b.joining x) (rate x) t := by
  let r := retime (w.p x)
  let u : r.I := path b.coefficients.change (fun y => (b.join y).start.le) x t
  have hu : u.val = TimeChange.physical (b.joining x) s.T (rate x) t :=
    b.inverse_eq x t ⟨ht,t.property.2⟩
  exact (r.clamp_eq u).symm.trans (congrArg r.clamp hu)

variable {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α P}
  {he : P.ε ≤ 1/10} {R Z₀ C' A lo' B U D V N : ℝ} {n₆ n₇ : ℕ}

theorem slow_coeff
    (r : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (z : Waves P he b U D V N) (x : Datum s)
    (t : Icc (params r z x).a 0) :
    (fun k => sample (params r z x) (row P (w.fb x) (w.extended.integrable x)) k t) =ᵐ[mixed]
      SourceCouplingSlow.path (p₀ := retime (w.p x)) P (show 1 ≤ m+2 by omega) (w.u x)
        (inverseClock (retime (w.p x)) (b.joining x) (rate x)) t := by
  have h := LateShearProfiles.slow (p := params r z x) (F := P) (r := retime (w.p x))
    (show 1 ≤ m+2 by omega) (w.u x)
    (path b.coefficients.change (fun y => (b.join y).start.le) x)
    (w.extended.integrable x) t
  have hh : path b.coefficients.change (fun y => (b.join y).start.le) x ((params r z x).clamp t) =
      inverseClock (retime (w.p x)) (b.joining x) (rate x) t :=
    (w.inverse x ((params r z x).clamp t) (by rw [clamped]; exact t.property.1)).trans
      (congrArg (inverseClock (retime (w.p x)) (b.joining x) (rate x)) (clamped _ t))
  unfold SourceCouplingSlow.path
  rw [← hh]
  exact h

end Family

end Gsqg.Plane.RealStrip.GeneralSlowPath
