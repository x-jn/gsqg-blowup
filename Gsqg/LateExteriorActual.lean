module

public import Gsqg.LateExteriorGraphs
public import Gsqg.ComparisonForcingFamily
public import Gsqg.LateSourceRealizes
public import Gsqg.LateSourceExteriorData

@[expose] public section

/-!
# The exterior contribution for an assigned late graph

The path-limit residue and the input to the source estimates agree
before zero projection. At time s, both the point of evaluation and
the reciprocal speed use the inverse physical time of the same strip.
-/

noncomputable section
namespace Gsqg.LateExteriorActual

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front both)
open VerticalJet (domain)
open Mixed (mixed)
open LateExteriorLimit (eval)
open LateExteriorIdentity (face aligned displace slow)
open LateQuadraticLimit (backward)
open LateSpace (Params Space)
open StripSourceTransfer (Span Coeff shift initial align RealValued)
open StripSourceResidual (back start)
open StripSourceAverage (value)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open TimeChange (clock physical freq)
open EarlyUniform (rate)
open ComparisonTerminalAssembly (decomposition)
open ComparisonForcingParts (weighted Selected Slow)
open ComparisonSpectral (Clock WeightedSpace)
open SlowFixedContinuous (retime)
open ComparisonLateOn (params strip Λ)
open ComparisonExterior (Fields)
open ComparisonScales (depth)
open ComparisonAssembly (cutoffLength)
open ExteriorSmooth (bandwidth)
open ExteriorPotential (constant)
open LateSourceLimit (SmallAt AnalyticAt input backward_small)
open LateExteriorGraphs (current atoms)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  (d : Fields I) (w : Waves P he b U D V N)
  (i : a.enlarge.space)
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}
  (hy : Selected P m K I b Y Z u)
  (hs : Slow (P := P) b Y (weighted Z u b))
  {hf : CriticalBand.Thin a.α P} {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {data : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}
  (z : Space P (params data w i))
  (cut : 2 * bandwidth (constant CV) (depth (a.L 0) Cw n) (Scales.D a.α (a.L 0) n) ≤ 1)

local instance firstCountable (d : Parameters) : FirstCountableTopology d.space := by
  let : TopologicalSpace.MetrizableSpace d.space := d.metrizable
  infer_instance

def model := LateExteriorIdentity.model d.u I.E ha hu d.gap d.constant d.ready cut

def family :=
  ComparisonForcingFamily.assigned w hs (model d cut) i

variable (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n)
  {ρ C₁ C₂ : ℝ}
  (hρ : 0 < ρ)
  (ah : AnalyticAt ρ C₁ (family d w i hs cut))
  (az : LateRadiusLimit.Analytic ρ C₂ (input z))
  (small : SmallAt (strip w i) (family d w i hs cut) (input z))
  (σ : Span (params data w i))

def contribution :=
  (LateSourceRealizes.potential (params data w i) ha hu hd' (strip w i)
    (family d w i hs cut)).exterior z

include hy hρ ah az small in
theorem evaluation (x : ℝ) (y : both P) :
    contribution d w i hs z cut hd' σ x y =
      LateExteriorSpectrum.exterior (model d cut) b.coefficients
        (fun i => (b.join i).start.le) i ((params data w i).clamp σ)
        x y (decomposition w i (Y i) z (current b i σ) x y)
        (Y i ((current b i σ,x),y)) := by
  let j := strip w i
  have hp (t : EarlySpectral.Scale (Q (a.L 0) (n+1))) :
      0 ≤ (LateSymbolLimit.clock j).val t :=
    j.data.frequency.le.trans ((LateSymbolLimit.clock j).property t)
  have h₁ := backward_small (F := P) hp hρ (ah.graph az) small.graph
  have h₂ := backward_small (F := P) hp hρ ah.slow small.slow
  exact LateExteriorSpectrum.late_physical (model d cut) b.coefficients w.positive
    (fun x => (b.join x).start.le) (fun x => (b.join x).boundary)
    (fun x => (b.join x).late) he i ((params data w i).clamp σ) x y
    (h₁.trans (by norm_num)) (h₂.trans (by norm_num))
    (LateExteriorGraphs.graph_eval w i hy hs z σ x y)
    (LateExteriorGraphs.slow_eval w i hy hs σ x y)

include hy hρ ah az small in
/-- The exterior term in the physical potential balance. -/
theorem real_part (x : ℝ) (y : both P) :
    let t := current b i σ
    let X := x / freq f (time (a.L 0)) (s.frame i).g t
    (contribution d w i hs z cut hd' σ x y).re =
      (ComparisonExterior.potential d.u I.E i t (X,y.val + decomposition w i (Y i) z t x y) -
       LateSlowPiece.stream (depth (a.L 0) Cw n) (fun t => I.E.V (i,t)) t
         (X,y.val + Y i ((t,x),y))) / rate s i t := by
  rw [evaluation d w i hy hs z cut hd' hρ ah az small σ]
  have h : ComparisonTerminalAssembly.start b i ≤ ((params data w i).clamp σ).val :=
    le_max_left _ _
  have heq := LateExteriorIdentity.exterior_re d.u I.E ha hu d.gap d.constant d.ready cut
    (fun x => (b.join x).start.le) b.coefficients i ((params data w i).clamp σ) x y
    (decomposition w i (Y i) z (current b i σ) x y) (Y i ((current b i σ,x),y)) h
  dsimp only at heq
  rw [LateExteriorIdentity.clamp_val] at heq
  exact heq

def localData (d : Fields I) (b : ComparisonClock.Clock s c₀ lo hi f) (i : a.enlarge.space) :=
  LateExteriorIdentity.localData d.u I.E d.gap d.constant d.ready
    (fun j => (b.join j).start.le) (fun j => (b.join j).boundary)
    (fun j => (b.join j).late) b.frequency.1 i

def timeline (b : ComparisonClock.Clock s c₀ lo hi f)
    (Z : a.enlarge.space → Clock (time (a.L 0))) (i : a.enlarge.space) :=
  SourceShearWindows.inverseClock (retime (Z i)) (b.joining i) (rate s i)

def initialSlow (d : Fields I) (P : Front) (b : ComparisonClock.Clock s c₀ lo hi f)
    (Z : a.enlarge.space → Clock (time (a.L 0)))
    (u : a.enlarge.space → WeightedSpace P m (time (a.L 0))) (i : a.enlarge.space) :=
  LateSourceExteriorData.background (localData d b i)
    (SourceCouplingSlow.path (p₀ := retime (Z i)) P (show 1 ≤ m+2 by omega) (u i) (timeline b Z i))

theorem timeline_eq (t : Icc (StripSourceResidual.start (localData d b i)) 0) :
    (timeline b Z i t).val = current b i t := by
  let p := retime (Z i)
  let v : p.I := ⟨current b i t,(b.join i).start.le.trans
    ((b.join i).late.rescale.back t.property).1,((b.join i).late.rescale.back t.property).2⟩
  exact congrArg Subtype.val (p.clamp_eq v)

include hy in
theorem slow_value (t : Icc (StripSourceResidual.start (localData d b i)) 0) (x : ℝ) (y : ModeLeibniz.profile P.ε) :
    value (initialSlow d P b Z u i t) x y = (Y i ((current b i t,x),y) : ℂ) := by
  refine (LateSourceExteriorData.slow_value (F := P) (p₀ := retime (Z i))
    (localData d b i) (show 1 ≤ m+2 by omega) (hy i).result.solution.1
    (timeline b Z i) t x y).trans ?_
  rw [timeline_eq d i t,(hy i).graph]
  rfl

theorem slow_integrable (t : Icc (StripSourceResidual.start (localData d b i)) 0) :
    Integrable (initialSlow d P b Z u i t) mixed := by
  let p := retime (Z i)
  let h : 1 ≤ m+2 := by omega
  have hv := SlowSynthesis.raw_integrable (p := p) (u i) (timeline b Z i t)
  have hi : Integrable
      (SourceCouplingSlow.path (p₀ := retime (Z i)) P h (u i) (timeline b Z i) t) mixed :=
    Mixed.integrable_ofDensity_iff.mpr ((SourceShearWindows.slowMap P h).integrable_comp hv)
  let A := (StripSourceResidual.reindex (KernelProfile.both_eq P)).toContinuousLinearEquiv.toContinuousLinearMap
  exact A.integrable_comp hi

def slowPart (data : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇)
    (d : Fields I) (w : Waves P he b U D V N) (i : a.enlarge.space)
    (Z : a.enlarge.space → Clock (time (a.L 0)))
    (u : a.enlarge.space → WeightedSpace P m (time (a.L 0))) :
    Span (params data w i) → Coeff P :=
  initialSlow d P b Z u i ∘ align (p := params data w i) rfl

def perturbed (data : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇)
    (d : Fields I) (w : Waves P he b U D V N) (i : a.enlarge.space)
    (Z : a.enlarge.space → Clock (time (a.L 0)))
    (u : a.enlarge.space → WeightedSpace P m (time (a.L 0))) :
    Span (params data w i) → Coeff P :=
  initial (p := params data w i) (F := P) (localData d b i) rfl (initialSlow d P b Z u i) (atoms w i)

include hy in
theorem slow_real :
    ∀ t, RealValued (F := P) (slowPart data d w i Z u t) := by
  intro t x y
  change value (initialSlow d P b Z u i (align (p := params data w i) rfl t)) x y =
    ((value (initialSlow d P b Z u i (align (p := params data w i) rfl t)) x y).re : ℂ)
  rw [slow_value d i hy,Complex.ofReal_re]

include hy in
theorem slow_shift (x : ℝ) (y : both P) :
    slow (slowPart data d w i Z u) σ x y = Y i ((current b i σ,x),y) := by
  unfold slow slowPart StripSourceTransfer.shift
  rw [Function.comp_apply,slow_value d i hy,Complex.ofReal_re]
  rfl

include hy in
theorem full_shift (x : ℝ) (y : both P) :
    displace (perturbed data d w i Z u) z σ x y =
      decomposition w i (Y i) z (current b i σ) x y := by
  let t : Icc (StripSourceResidual.start (localData d b i)) 0 := align (p := params data w i) rfl σ
  have hi := slow_integrable (P := P) (Z := Z) (u := u) d i t
  have hj := LateExteriorGraphs.travelling_integrable w i σ.property.2
  change (value (initialSlow d P b Z u i t +
      StripSourceResidual.wave P (atoms w i σ)) x (face y)).re +
    (value (StripSourceTransfer.row z σ) x (face y)).re = _
  rw [StripSourceResidual.value_add hi hj,slow_value d i hy,
    LateExteriorGraphs.travelling_profile w i σ.property.2,StripSourceTransfer.row_value,
    decomposition,LateExteriorGraphs.late_clock w i σ,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re,← add_assoc]
  rfl

include hy hρ ah az small in
/-- Comparison is needed on the contraction ball, where both analytic
heights are small. Nothing is asserted outside the two vertical discs. -/
theorem physical_eq (hm : 0 ≤ Cw+6) :
    let D := localData d b i
    let dv := D.input ha hu (zero_lt_one.trans_le (ExteriorPotential.const_ge d.constant))
      hm w.lower cut
    contribution d w i hs z cut hd' =
      LateSourceExterior.physical D (p := params data w i) rfl dv
        (initialSlow d P b Z u i) (atoms w i) z := by
  intro D dv
  funext t x y
  rw [evaluation d w i hy hs z cut hd' hρ ah az small t]
  have ht := LateExteriorIdentity.aligned_eq d.u I.E ha hu d.gap d.constant d.ready cut
    (fun j => (b.join j).start.le) (fun j => (b.join j).boundary)
    (fun j => (b.join j).late) b.frequency.1 hm w.lower
    (p := params data w i) (F := P) b.coefficients i rfl
    (slowPart data d w i Z u) (perturbed data d w i Z u) z
    (slow_real (data := data) d w i hy) t x y
  rw [full_shift d w i hy z t,slow_shift d w i hy t] at ht
  exact ht.symm
end Gsqg.LateExteriorActual
