module

public import Gsqg.LateShearFamily
public import Gsqg.LateShearTransport

@[expose] public section

/-!
# Assigned shear terms for Lemmas 5.8 and 5.12

The potential for the transport estimates is computed from exactly the
spectra in the source used by the late selector. The four graphs are
the slow solution, the varying pair, the frozen tail and the correction.
-/

noncomputable section
namespace Gsqg.LateShearPhysical

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front)
open LateShearProfiles (row)
open LateExteriorBounds (sample)
open ComparisonWaves (Waves)
open ComparisonForcingParts (Slow leading tail weighted leading_output tail_output)
open ComparisonLateOn (Λ strip params)
open StripSpace StripSource Outer FirstStretch Scales
open EarlyUniform (rate)
open SourceShearWindows (inverseClock slowGraph fundamental)
open ComparisonSpectral (Clock WeightedSpace)
open SlowFixedContinuous (retime)
open LateShearFamily (background reference actual slow_coeff leading_coeff tail_coeff)
open LateSourceScale (Realizes)
open LateSpectralLimit (embed)
open LateShearLimit (joined joinedValue)
open LateExteriorLimit (project)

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

def potential (z : LateSpace.Space P (params r w x)) (Z : Clock (time (a.L 0)))
    (u : WeightedSpace P m (time (a.L 0))) : LateSourceScale.Field P (params r w x) :=
  LateSourceTransport.full (reference b x) (actual b x)
    (slowGraph (p₀ := retime Z) P (show 1 ≤ m+2 by omega) u (inverseClock (retime Z) (b.joining x) (rate s x)))
    (fundamental P (w.z x))
    (SourceShearWindows.tail P (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower)) z

def bhat (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :
    C(EarlySpectral.Scale (Q (a.L 0) (n+1)),ℝ) :=
  let V : C(a.enlarge.space × EarlySpectral.Scale (Q (a.L 0) (n+1)),ℝ) :=
    ⟨_,b.coefficients.Bhat⟩
  V.curry x

/-- The unprojected potential at the same Fourier rows as the late graph. -/
def chosen (hs : Slow (P := P) b Y (weighted Z u b)) (z : LateSpace.Space P (params r w x)) :
    LateSourceScale.Field P (params r w x) :=
  fun t q y => joinedValue (LateSymbolLimit.background (strip w x)) (bhat b x)
    (row P (weighted Z u b x) (hs.integrable x))
    (row P (leading w x) ((leading_output w).integrable x))
    (row P (tail w x) ((tail_output w).integrable x))
    (row P (LateSynthesis.U z) (LateSynthesis.integrable z)) q ((params r w x).clamp t) y

open LateShearRealizes (profile_slow profile_fundamental profile_tail)

/-- All ingredients are compared on one closed interval. The inverse
reindexing is performed before the potential is composed. -/
private theorem evaluate {F : Front} (p : LateSpace.Params) (B b : C(p.I,ℝ))
    (g h j : LateShearLimit.Space p.I F) (z : LateSpace.Space F p)
    (B₀ b₀ : ℝ → ℝ) (g₀ h₀ j₀ : SourceShearWindows.Profile F)
    (t : Icc p.a 0) (q : ℝ) (y : Weighted.both F)
    (hB : B (p.clamp t) = B₀ t) (hb : b (p.clamp t) = b₀ t)
    (hg : LateShearRealizes.profile p g t = g₀ t)
    (hh : LateShearRealizes.profile p h t = h₀ t)
    (hj : LateShearRealizes.profile p j t = j₀ t) :
    joinedValue B b g h j (row F (LateSynthesis.U z) (LateSynthesis.integrable z))
      q (p.clamp t) y = LateSourceTransport.full B₀ b₀ g₀ h₀ j₀ z t q y := by
  rw [LateShearProfiles.correction z,LateShearTransport.joined_eq p]
  simp only [LateSourceTransport.full,LateSourceTransport.trace,hB,hb,hg,hh,hj]

/-- Equality of physical potentials, before passing to horizontal increments. -/
theorem formula (hs : Slow (P := P) b Y (weighted Z u b)) :
    chosen r w x hs = fun z => potential r w x z (Z x) (u x) := by
  funext z t q y
  have hb : bhat b x ((params r w x).clamp t) = actual b x t :=
    LateShearFamily.transverse r w x t
  have hs' := profile_slow (params r w x)
    (row P (weighted Z u b x) (hs.integrable x)) (r := retime (Z x))
    (show 1 ≤ m+2 by omega) (u x) (inverseClock (retime (Z x)) (b.joining x) (rate s x))
    t (slow_coeff r w x hs t)
  have he' := profile_fundamental (params r w x)
    (row P (leading w x) ((leading_output w).integrable x)) (w.z x) t (leading_coeff r w x t)
  have ht' := profile_tail (params r w x)
    (row P (tail w x) ((tail_output w).integrable x))
    (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower) t (tail_coeff r w x t)
  exact evaluate (params r w x) (LateSymbolLimit.background (strip w x)) (bhat b x)
    (row P (weighted Z u b x) (hs.integrable x))
    (row P (leading w x) ((leading_output w).integrable x))
    (row P (tail w x) ((tail_output w).integrable x)) z (reference b x) (actual b x)
    (slowGraph (p₀ := retime (Z x)) P (show 1 ≤ m+2 by omega) (u x)
      (inverseClock (retime (Z x)) (b.joining x) (rate s x)))
    (fundamental P (w.z x))
    (SourceShearWindows.tail P (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower))
    t q y (background r w x t) hb hs' he' ht'

theorem realizes (hs : Slow (P := P) b Y (weighted Z u b))
    (z : LateSpace.Space P (params r w x)) :
    Realizes (params r w x)
      (sample (params r w x) (project (joined (LateSymbolLimit.background (strip w x)) (bhat b x)
        (row P (weighted Z u b x) (hs.integrable x))
        (row P (leading w x) ((leading_output w).integrable x))
        (row P (tail w x) ((tail_output w).integrable x))
        (row P (LateSynthesis.U z) (LateSynthesis.integrable z)))))
      (potential r w x z (Z x) (u x)) := by
  rw [← show chosen r w x hs z = _ from congrFun (formula r w x hs) z]
  exact LateShearRealizes.realizes (params r w x) (LateSymbolLimit.background (strip w x))
    (bhat b x) (row P (weighted Z u b x) (hs.integrable x))
    (row P (leading w x) ((leading_output w).integrable x))
    (row P (tail w x) ((tail_output w).integrable x))
    (row P (LateSynthesis.U z) (LateSynthesis.integrable z))

end Gsqg.LateShearPhysical
