module

public import Gsqg.ComparisonForcingStage
public import Gsqg.ComparisonSolvableData
public import Gsqg.LateAssignedInputs
public import Gsqg.LateAssignedTransport
public import Gsqg.LateExteriorActual
public import Gsqg.LateSourceBridge

@[expose] public section

/-!
# Exterior part of the assigned strip source

Only the values on the closed ball enter the selector. On this ball
the path-valued exterior potential has the same physical evaluation
as the field used for the two residuals and the contraction estimate.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.ComparisonSolved

open Weighted (Front)
open LateSpace (Params)
open LateContraction (ball)
open LateSourcePhysical (Potential)
open LateSourceLimit (SmallAt input)
open LateSpectralLimit (Disc)
open LateSourceBridge (fields)
open LateSourceExteriorData (of_stage)
open LateExteriorActual (localData model initialSlow)
open ComparisonLateOn (strip params)
open ComparisonForcingParts (Selected Slow weighted)
open ComparisonForcingFamily (assigned)
open ComparisonSpectral (Clock WeightedSpace)
open ComparisonWaves (Waves)
open ComparisonExterior (Fields)
open ComparisonAssembly (cutoffLength)
open ComparisonScales (depth)
open ComparisonSolvableData (Data)
open StripSpace StripSource Outer FirstStretch Scales

set_option maxRecDepth 16000
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 140000

theorem exterior_on_ball {F : Front} {p : Params} {lam : ℝ → ℝ}
    {R S : Potential F p} (h : Potential.Exterior p lam S)
    (he : ∀ z : Disc F p, R.exterior z.val = S.exterior z.val) :
    Potential.Exterior p lam R := by
  have e (z : LateSpace.Space F p) (hz : ‖z‖ ≤ ball p.Q) :
      R.exterior z = S.exterior z := he ⟨z,mem_closedBall_zero_iff.mpr hz⟩
  constructor
  · have hz : ‖(0 : LateSpace.Space F p)‖ ≤ ball p.Q := by
      rw [norm_zero,ball]
      exact Real.rpow_nonneg (zero_le_one.trans p.w.large) _
    rw [e 0 hz]
    exact h.wave
  · intro u v hu hv
    rw [e u hu,e v hv]
    exact h.difference u v hu hv

variable {a : Parameters} {c C τ c₀ lo f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo U f}
  {R Z₀ C' : ℝ}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

theorem exterior_data (d : Fields I) (b : ComparisonClock.Clock s c₀ lo U f)
    (x : a.enlarge.space) : LateSourceExteriorData.External (localData d b x) :=
  ⟨LateExteriorIdentity.rate d.u I.E d.gap d.constant d.ready
      (fun j => (b.join j).start.le) (fun j => (b.join j).boundary)
      (fun j => (b.join j).late) b.frequency.1 x,
    LateExteriorIdentity.jets_measurable d.u I.E d.gap d.constant d.ready
      (fun j => (b.join j).start.le) (fun j => (b.join j).boundary)
      (fun j => (b.join j).late) b.frequency.1 x,
    LateExteriorIdentity.theta_continuous d.u I.E d.gap d.constant d.ready
      (fun j => (b.join j).start.le) (fun j => (b.join j).boundary)
      (fun j => (b.join j).late) b.frequency.1 x⟩

theorem exterior (A : Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo Cw n₆ n₇ m)
    (hext : ComparisonSolvableData.Exterior ha hu P CV Cw c lo c₀ U V N n₆ n₇ (L (a.L 0) n))
    (d : Fields I) (heqc : a.c = a.α*c/2)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n) (w : Waves P he b U D V N)
    (hy : Selected P m K I b Y Z u) (hs : Slow (P := P) b Y (weighted Z u b))
    (x : a.enlarge.space)
    (cut : 2 * ExteriorSmooth.bandwidth (ExteriorPotential.constant CV)
      (depth (a.L 0) Cw n) (Scales.D a.α (a.L 0) n) ≤ 1)
    (hsmall : ∀ z : Disc P (params A.scale.prepared w x),
      SmallAt (strip w x) (assigned w hs (model d cut) x) (input z.val)) :
    Potential.Exterior (params A.scale.prepared w x) (strip w x).κ
      (fields A.scale.prepared (strip w x) hd' (assigned w hs (model d cut) x)) := by
  let p := params A.scale.prepared w x
  let E := localData d b x
  let G := assigned w hs (model d cut) x
  have hp := LateAssignedTransport.matching A.scale.prepared w x
  have hw := LateClock.physical A.scale.prepared (strip w x)
  have ht := ComparisonForcingStage.stage A.scale w hy x
  have hslow (s : Icc (StripSourceResidual.start E) 0) (X : ℝ) (y : ModeLeibniz.profile P.ε) :
      let Y₀ := StripSourceAverage.value (initialSlow d P b Z u x s) X y
      Y₀ = (Y₀.re : ℂ) := by
    dsimp only
    rw [LateExteriorActual.slow_value d x hy,Complex.ofReal_re]
  have hdr := of_stage E he (p := p) rfl (exterior_data d b x) hp hw ht
    A.scale.frequency.2 A.scale.pos.le hslow
    (fun _ hh => LateExteriorGraphs.travelling_real w x hh)
  obtain ⟨hC,hm,hlo,hΞ,hspec⟩ := hext
  rw [← heqc] at hspec
  let source := E.input ha hu hC hm hlo hΞ
  let B := initialSlow d P b Z u x
  let W := LateExteriorGraphs.atoms w x
  let r := fields A.scale.prepared (strip w x) hd' G
  let r₀ := { r with exterior := LateSourceExterior.physical E (p := p) rfl source B W }
  have hr : Potential.Exterior p (strip w x).κ r₀ :=
    hspec E (p := p) rfl A.scale.frequency.2 hp hw hdr r₀ rfl
  refine exterior_on_ball hr ?_
  obtain ⟨ρ,hρ,hradius,C₁,han⟩ := ComparisonForcingFamily.analytic w hy hs
    (ComparisonForcingFamily.path w (model d cut).smooth)
    (ComparisonForcingFamily.path w (model d cut))
  have hR : LateSynthesis.radiusOK p ρ :=
    ⟨hρ,fun t => hradius.trans ((A.scale.prepared.radius_lower _).2 t)⟩
  intro z
  exact LateExteriorActual.physical_eq (data := A.scale.prepared) d w x hy hs z.val cut hd'
    hρ (han x) (LateSourceLimit.input_analytic z hR) (hsmall z) hm

end Gsqg.ComparisonSolved
