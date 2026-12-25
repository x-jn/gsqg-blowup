module

public import Gsqg.ComparisonActualPotential
public import Gsqg.ComparisonForcingQuadratic
public import Gsqg.ComparisonForcingStage
public import Gsqg.ComparisonFrozenGraph
public import Gsqg.LateShearFamily
public import Gsqg.ComparisonSolvableData
public import Gsqg.LateAssignedTransport

@[expose] public section

/-!
# The quadratic part of the late physical potential

The cutoff and all three background paths are the ones used in the
source estimates. The final term has its own constant frequency.
-/

noncomputable section
namespace Gsqg.ComparisonSolved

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
set_option maxHeartbeats 2200000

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
open ComparisonForcingFamily (path)
open LateSourceBridge (fields)
open ComparisonSolvableData (Data)

theorem quadratic (A : Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo Cw n₆ n₇ m)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n) (w : Waves P he b U D V N)
    (hy : Selected P m K I b Y Z u) (hs : Slow (P := P) b Y (weighted Z u b))
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α) (x : a.enlarge.space) :
    Potential.Quadratic (params A.scale.prepared w x) (strip w x).κ
      (SourceCouplingPaid.A ha hu P he lo U V N)
      (fields A.scale.prepared (strip w x) hd' (assigned w hs J x)) := by

  let r := A.scale.prepared
  let G := assigned w hs J x
  have hs₀ := ComparisonForcingStage.stage A.scale w hy x
  obtain ⟨_,ht⟩ := LateAssignedTransport.paid r w x A.scale.price
    A.scale.prices.mode A.scale.frequency.2
  refine ComparisonForcingQuadratic.paid (p := params r w x)
    (W := strip w x) (u := G.slow) (e := G.ell) (v := G.tail)
    (G₀ := LateSourceLimit.frozenGraph G) (hd := hd')
    A.actual rfl A.scale.frequency rfl (LateClock.physical r (strip w x))
    ht hs₀ ?_ ?_ ?_ ?_ rfl
  · exact LateShearFamily.slow_coeff r w x hs
  · exact LateShearFamily.leading_coeff r w x
  · exact LateShearFamily.tail_coeff r w x
  · intro t
    exact ComparisonFrozenGraph.frozen_eq r w hs (path w J.smooth) (path w J)
      x t (ht.1.inf t t.property)

end Gsqg.ComparisonSolved
