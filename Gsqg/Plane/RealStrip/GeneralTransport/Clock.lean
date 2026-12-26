module

public import Gsqg.GeneralTransport
public import Gsqg.Plane.RealStrip.GeneralWaves

@[expose] public section

/-!
# Lemma 5.8 for shear and cutoff on the full data space

The two shears are compared on the inverse clock of the datum.
The analytic radius and both weights use this same clock.
The cutoff exponent is the independent parameter CM of Section 5.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralTransport
open Set
open scoped Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open ComparisonLateOn (Λ)
open StripTimes (epsilon)
open TimeChange (transverse)
open Gsqg.LateParameters (Prepared)
open Gsqg.SourceCutoffPrice (Matching)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {s : Params} {lo f U D V N R Z C' B A₀ lo' : ℝ}
    {n₆ n₇ : ℕ} {b : Clock s lo U f}
    {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}

abbrev cut (b : Clock s lo U f) (x : Datum s) :=
  SourceShear.shear (b.joining x) s.T (rate x) (transverse x.frame)

variable (r : Prepared b.valid.alpha b.valid.upper hf R s.l f Z C' A₀ lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (x : Datum s)

theorem matching : Matching (params r w x) s.l f :=
  Gsqg.GeneralTransport.matching r w.original (x.base b.valid)

theorem follows : Gsqg.LateLinearPotential.Follows (params r w x)
    (LateSymbolLimit.clock (w.trace x)) (w.trace x).κ :=
  Gsqg.GeneralTransport.follows r w.original (x.base b.valid)

theorem cut_continuous (b : Clock s lo U f) (x : Datum s) :
    ContinuousOn (cut b x) (TimeChange.span (b.joining x) s.T (rate x)) :=
  Gsqg.GeneralTransport.cut_continuous b.original (x.base b.valid)

theorem estimate (x : Datum s) (b : Clock s lo U f) :
    ∀ t ∈ TimeChange.span (b.joining x) s.T (rate x),
      |cut b x t - SourceShear.shear (b.joining x) s.T (rate x) x.b₀ t| ≤ epsilon s.l^2 :=
  Gsqg.GeneralTransport.estimate (x.base b.valid) b.original

end Gsqg.Plane.RealStrip.GeneralTransport
