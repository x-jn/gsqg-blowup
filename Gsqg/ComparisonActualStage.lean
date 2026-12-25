module

public import Gsqg.ComparisonActualQuadratic
public import Gsqg.ComparisonActualSymmetry
public import Gsqg.ComparisonForcingMass
public import Gsqg.LateAssignedSource
public import Gsqg.LateAssignedExterior
public import Gsqg.LateActualEquation

@[expose] public section

/-!
# Solving the assigned late strip

All estimates refer to the same slow graph, the same frozen tower and
the same two exterior paths. In particular the common analytic radius
and the smallness estimates apply before selecting any correction.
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

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : Parameters} {c C τ c₀ lo f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo U f}
  {w : Waves P he b U D V N}
open ComparisonSolvableData (Data)
open ComparisonForcingFamily (path)

variable {R Z₀ C' : ℝ}

set_option synthInstance.maxHeartbeats 150000

theorem stage
    (A : Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N R Z₀ C' lo Cw n₆ n₇ m)
    (hx : ComparisonSolvableData.Exterior ha hu P CV Cw c lo c₀ U V N n₆ n₇ (L (a.L 0) n))
    (hp : LateQuadraticMass.Prices lo U V N (Λ a.α) c₀ n₆ n₇ (L (a.L 0) n))
    (d : Fields I) (w : Waves P he b U D V N)
    (hc : 0 < c) (_hc' : c ≤ 1) (_hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (_hc₀ : 0 < c₀) (_hc₀' : c₀ ≤ 1) (_hle : c₀ ≤ ((a.α*c/2)/2)/16)
    (_hv : 1 ≤ CV) (_hw : 2 ≤ Cw) (_hg : 0 < γ) (_hg' : γ ≤ 1/16)
    (heqc : a.c = a.α*c/2) (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0)) (_hm : 2 ≤ m)
    (h : ComparisonSpectral.Local P m a.α C CV Cw lo U (L (a.L 0) n)) :
    Solver d w A.scale.prepared m := by
  have hcut : 2 * ExteriorSmooth.bandwidth (ExteriorPotential.constant CV)
      (ComparisonScales.depth (a.L 0) Cw n) (Scales.D a.α (a.L 0) n) ≤ 1 := by
    obtain ⟨_,_,_,hΞ,_⟩ := hx
    exact hΞ
  have hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n := by
    obtain ⟨hl,_⟩ := A.scale.price
    exact hl
  let J := LateExteriorIdentity.model d.u I.E ha hu d.gap d.constant d.ready hcut
  have hj := ComparisonActualSymmetry.model d.u I.E ha hu d.gap d.constant d.ready hcut
  apply actual A.scale.toData hd' hb hlog ht.le ht' h
  intro K hK Y hY Z u hy hs
  refine ⟨J,fun x => ?_⟩
  let r := A.scale.prepared
  have ht₀ := LateAssignedSource.actual A.scale w x hd' hb hlog ht.le ht' hc hy hs
    (path w J.smooth) (path w J)

  have hsmall := ComparisonForcingMass.small A.scale w hp hy hs (path w J.smooth) (path w J) x
  obtain ⟨_,htw⟩ := LateAssignedTransport.paid r w x A.scale.price
    A.scale.prices.mode A.scale.frequency.2
  exact priced (A := A.scale.toData) (w := w) (hs := hs) (J := J) hy
    (SourceCouplingPaid.A_nonneg ha hu P he lo U V N) rfl x hsmall
    (quadratic A hd' w hy hs J x) ht₀.1
    (exterior A hx d heqc hd' w hy hs x hcut hsmall) ht₀.2
    (ComparisonActualSymmetry.symmetric (A := A.scale.toData) (hd' := hd') hy hj x hsmall)
    (LateActualEquation.identity (r := r) w hs x d hy hcut hd' hsmall
      (fun t => htw.1.inf t t.property))

end Gsqg.ComparisonSolved
