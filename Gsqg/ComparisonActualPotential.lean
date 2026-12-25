module

public import Gsqg.ComparisonActual
public import Gsqg.LateSourceBridge

@[expose] public section

/-!
# Estimates and symmetries for the actual late source

Use the integrated estimates on the continuous and atomic parts of a
single source. The norm supplied to the selector includes its T₂ term.
-/

noncomputable section
namespace Gsqg.ComparisonSolved

open LateSourceBridge (fields)
open LateSourceAssembly (Symmetric)
open LateSourceAggregate (Remainder)
open LateSourceParts (discrepancy)
open Metric
open ComparisonForcingParts (Selected weighted Slow)
open ComparisonForcingFamily (assigned)
open ComparisonSpectral (Clock WeightedSpace)
open ComparisonAssembly (cutoffLength)
open LateExteriorSpectrum (Model)
open LateSourcePhysical (Potential)
open LateSourceAssembly (Bounds)
open LateSourceLimit (term SmallAt)
open LateSpectralLimit (Disc)
open LateContraction (ball)
open Set Filter MeasureTheory
open Weighted (Front)
open EarlySpectral (Primed)
open Mixed (mixed)
open StripTimes (q nextScale)
open ComparisonProfiles (Late)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonExterior (Fields)
open TimeChange (freq)
open EarlyUniform (rate)
open ComparisonLateOn (Λ strip params Correction graph spectrum Verified Solver)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {a : Parameters} {c C τ c₀ lo f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo U f}
  {w : Waves P he b U D V N}

variable {R Z₀ C' B M : ℝ}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

variable {A : ComparisonScaleSelection.Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo B M n₆ n₇ m}
  {hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n}
  {hs : Slow (P := P) b Y (weighted Z u b)}
  {J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α}

abbrev evaluated (A : ComparisonScaleSelection.Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo B M n₆ n₇ m)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n) (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α)
    (x : a.enlarge.space) :=
  fields A.prepared (strip w x) hd' (assigned w hs J x)

theorem priced (hy : Selected P m K I b Y Z u)
    {price : ℝ} (hk : 0 ≤ price) (hb : B = price+2) (x : a.enlarge.space)
    (hsmall : ∀ z : Disc P (params A.prepared w x),
      SmallAt (strip w x) (assigned w hs J x) (LateSourceLimit.input z.val))
    (hq : Potential.Quadratic (params A.prepared w x) (strip w x).κ price
      (evaluated A hd' w hs J x))
    (ht : Potential.Transport (params A.prepared w x) (strip w x).κ
      (evaluated A hd' w hs J x))
    (hext : Potential.Exterior (params A.prepared w x) (strip w x).κ
      (evaluated A hd' w hs J x))
    (h₂ : ∀ z v : LateSpace.Space P (params A.prepared w x),
      Remainder (params A.prepared w x) (strip w x).κ
        (discrepancy ha hu hd' (strip w x).κ z - discrepancy ha hu hd' (strip w x).κ v) ‖z-v‖)
    (hsym : ∀ z : Disc P (params A.prepared w x),
      Symmetric (params A.prepared w x) ((evaluated A hd' w hs J x).total z.val))
    (hid : ∀ z : Disc P (params A.prepared w x),
      ∀ t X y, ((evaluated A hd' w hs J x).total z.val t X y).re =
        LateEvolution.actual d w x (Y x) z.val t X y) :
    Priced A hd' d w hs J x := by
  obtain ⟨ρ,hρ,hr,C₁,h₁⟩ := ComparisonForcingFamily.analytic w hy hs
    (ComparisonForcingFamily.path w J.smooth) (ComparisonForcingFamily.path w J)
  have hR : LateSynthesis.radiusOK (params A.prepared w x) ρ :=
    ⟨hρ,fun t => hr.trans ((A.prepared.radius_lower _).2 t)⟩
  refine ⟨hsmall,evaluated A hd' w hs J x,?_,?_⟩
  · exact LateSourceBridge.actual A.prepared (strip w x) he hd' (assigned w hs J x)
      hk hb hR (h₁ x) hsmall hq ht hext h₂ hsym
  · intro z hz
    exact hid ⟨z,mem_closedBall_zero_iff.mpr hz⟩

end Gsqg.ComparisonSolved
