module

public import Gsqg.GeneralWaves
public import Gsqg.Plane.RealStrip.GeneralClock
public import Gsqg.Plane.RealStrip.LateSynthesis

@[expose] public section

/-!
# The common waves for real data

The frozen tower and the varying mode come from one selected family on
the symmetric input space. Both exterior paths are erased before every
evaluation. Equal matrix and reference paths therefore give identical
waves, even at the join and on the constant extension.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.GeneralWaves

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open StripTimes (exponent epsilon)
open StripWave (mu)
open EarlyModes (Regular Positive)
open StripWaveAssembly (AtScale Frozen SourceReady)
open StripWaveTail (coeff zeta)
open WaveAssembly (seed)
open WaveVarying (ell)
open GraphContinuity (Space)
open FirstScale (duration)
open ComparisonLateOn (Λ)
open TimeChange (clock freq physical)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi f U D V N : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f}

def start (b : Clock s lo hi f) (x : Datum s) := clock s.T (rate x) (b.joining x)

theorem large (b : Clock s lo hi f) : 0 < s.L := Real.rpow_pos_of_pos b.valid.hl _

/-- The joining time and frame in this strip are definitionally the ones
seen by the selected symmetric wave family. -/
def strip (b : Clock s lo hi f) (x : Datum s) :
    WaveTrace.Strip (duration s.c₀ f s.L) s.Q (Λ s.α) f :=
  Gsqg.GeneralWaves.strip b.original (x.base b.valid)

@[simp] theorem start_base (b : Clock s lo hi f) (x : Datum s) (hs : GeneralInputs.Valid s) :
    start b (ofSymmetric (x.base hs)) = start b x := rfl

@[simp] theorem strip_base (b : Clock s lo hi f) (x : Datum s) (hs : GeneralInputs.Valid s) :
    strip b (ofSymmetric (x.base hs)) = strip b x := rfl

theorem strip_congr (b : Clock s lo hi f) {x y : Datum s}
    (hM : x.val.1 = y.val.1) (hb : x.val.2.1 = y.val.2.1) : strip b x = strip b y :=
  congrArg (Gsqg.GeneralWaves.strip b.original) (x.base_congr b.valid hM hb)

structure Waves (F : Front) (he : F.ε ≤ 1/10) (b : Clock s lo hi f) (U D V N : ℝ) where
  original : Gsqg.GeneralWaves.Waves F he b.original U D V N

namespace Waves
variable (w : Waves F he b U D V N)
include w

theorem large : 0 < s.L := w.original.large
theorem coeff_pos : 0 < s.c₀ := w.original.coeff_pos
theorem lower : 0 < lo := w.original.lower
theorem positive : 0 < f := w.original.positive
theorem regular : Regular b.valid.alpha b.valid.upper F s.L f := w.original.regular

abbrev K := w.original.K
abbrev G := w.original.G
abbrev g := w.original.g
abbrev tower := w.original.tower

theorem frozen : Frozen w.tower N := w.original.frozen

def z (x : Datum s) : ℝ → Space F 1 := w.original.z (x.base b.valid)

theorem mode (x : Datum s) : Positive w.g D (strip b x) (w.z x) :=
  w.original.mode (x.base b.valid)

theorem bound (x : Datum s) : ‖seed w.g 1‖ ≤ V :=
  w.original.bound (x.base b.valid)

theorem ready (x : Datum s) : let j := strip b x
    SourceReady j.start (duration s.c₀ f s.L) s.Q s.L f (Λ s.α) U D V N
      (epsilon s.l) j.κ (w.z x) (seed w.g 1) (coeff w.tower) :=
  w.original.ready (x.base b.valid)

@[simp] theorem z_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    w.z (ofSymmetric (x.base hs)) = w.z x := rfl

theorem z_congr {x y : Datum s} (hM : x.val.1 = y.val.1)
    (hb : x.val.2.1 = y.val.2.1) : w.z x = w.z y :=
  congrArg w.original.z (x.base_congr b.valid hM hb)

end Waves

/-- A single realization serves the full real data space. -/
theorem realize (b : Clock s lo hi f)
    (hr : Regular b.valid.alpha b.valid.upper F s.L f)
    (hw : AtScale b.valid.alpha b.valid.upper F he s.l s.c₀ f s.c s.C s.τ U D V N) :
    Nonempty (Waves F he b U D V N) := by
  obtain ⟨w⟩ := Gsqg.GeneralWaves.realize b.original hr hw
  exact ⟨⟨w⟩⟩

def Waves.trace (w : Waves F he b U D V N) (x : Datum s) :
    WaveTrace.Strip (LateParameters.T s.l f s.c₀) s.Q (Λ s.α) f :=
  w.original.trace (x.base b.valid)

@[simp] theorem Waves.trace_base (w : Waves F he b U D V N) (x : Datum s)
    (hs : GeneralInputs.Valid s) : w.trace (ofSymmetric (x.base hs)) = w.trace x := rfl

theorem Waves.trace_congr (w : Waves F he b U D V N) {x y : Datum s}
    (hM : x.val.1 = y.val.1) (hb : x.val.2.1 = y.val.2.1) : w.trace x = w.trace y :=
  congrArg w.original.trace (x.base_congr b.valid hM hb)

variable {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α F}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}

abbrev params (r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (x : Datum s) :=
  r.params (w.trace x)

@[simp] theorem params_base
    (r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (x : Datum s) (hs : GeneralInputs.Valid s) :
    params r w (ofSymmetric (x.base hs)) = params r w x := rfl

theorem params_congr
    (r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) {x y : Datum s}
    (hM : x.val.1 = y.val.1) (hb : x.val.2.1 = y.val.2.1) : params r w x = params r w y :=
  congrArg r.params (w.trace_congr hM hb)

abbrev Correction (r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) :=
  ∀ x : Datum s, RealStrip.Correction.Space F (params r w x)

def decomposition {p : LateSpace.Params} (w : Waves F he b U D V N) (x : Datum s)
    (Y : LevelGraph.Point → ℝ) (z : RealStrip.Correction.Space F p) (t u y : ℝ) :=
  Y ((t,u),y) +
    (ell (w.z x) (clock s.T (rate x) t) u y).re +
    (zeta w.tower s.L (clock s.T (rate x) t) u y).re +
    (GraphIncrement.profile (StarProduct.synth Mixed.mixed
      (RealStrip.LateSynthesis.row z (clock s.T (rate x) t)) u) y).re

def graph (w : Waves F he b U D V N) (Y : Datum s → LevelGraph.Point → ℝ)
    (z : Correction r w) (x : Datum s) (p : LevelGraph.Point) :=
  decomposition w x (Y x) (z x) p.1.1 p.1.2 p.2

def spectrum (w : Waves F he b U D V N) (z : Correction r w) :
    Datum s → EarlySpectral.Fourier s.Q F.ε :=
  fun x => RealStrip.LateSynthesis.U (z x)

end Gsqg.Plane.RealStrip.GeneralWaves
