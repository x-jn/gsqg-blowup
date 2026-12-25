module

public import Gsqg.GeneralExteriorGraphs
public import Gsqg.GeneralForcingFamily
public import Gsqg.LateSourceExteriorData

@[expose] public section

/-!
# Evaluation of the exterior source for the selected graph

On the comparison interval, reconstruct both real graph arguments at
the same physical time. This identifies the source used in the estimates
with that used in the equation, including the multiplier from the
time change and the subtraction of the smooth slow potential.
-/

noncomputable section
namespace Gsqg.GeneralExteriorActual

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front both)
open Mixed (mixed)
open LateExteriorIdentity (face displace slow)
open LateSpace (Space)
open StripSourceTransfer (Span Coeff initial align RealValued)
open StripSourceAverage (value)
open GeneralWaves (Waves decomposition params)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralSlowPath (Family)
open TimeChange (freq)
open SlowFixedContinuous (retime)
open ComparisonLateOn (Λ)
open GeneralExterior (Fields)
open LateSourceLimit (SmallAt AnalyticAt input)
open GeneralExteriorGraphs (current atoms)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N K : ℝ} {m : ℕ}
  {P : Front} {he : P.ε ≤ 1/10} {b : Clock s lo hi f}
  (d : Fields s) (w : Waves P he b U D V N) (i : GeneralInputs.Datum s)
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ} (hy : Family P m K b Y)
  {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α P}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {data : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}
  (z : Space P (params data w i))

def family := GeneralForcingFamily.assigned w hy d i

variable (hd' : 8 ≤ s.d) {ρ C₁ C₂ : ℝ}
  (hρ : 0 < ρ)
  (ah : AnalyticAt ρ C₁ (family d w i hy))
  (az : LateRadiusLimit.Analytic ρ C₂ (input z))
  (small : SmallAt (w.trace i) (family d w i hy) (input z))
  (σ : Span (params data w i))

def contribution :=
  (LateSourceRealizes.potential (params data w i) ha hu hd' (w.trace i)
    (family d w i hy)).exterior z

include hρ ah az small in
theorem evaluation (x : ℝ) (y : both P) :
    contribution d w i hy z hd' σ x y =
      LateExteriorSpectrum.exterior (GeneralExteriorIdentity.model d) b.coefficients
        (fun i => (b.mem i).1) i ((params data w i).clamp σ)
        x y (decomposition w i (Y i) z (current b i σ) x y)
        (Y i ((current b i σ,x),y)) :=
  GeneralExteriorIdentity.evaluation (p := params data w i) d b b.coefficients i z
    (fun j => (b.join j).boundary) (fun j => (b.join j).late)
    hd' (w.trace i) (family d w i hy) rfl rfl he hρ ah az small σ x y
    (GeneralExteriorGraphs.graph_eval w i hy z σ x y)
    (GeneralExteriorGraphs.slow_eval w i hy σ x y)

include hρ ah az small in
theorem real_part (x : ℝ) (y : both P) :
    let t := current b i σ
    let X := x / freq f s.T i.frame.g t
    (contribution d w i hy z hd' σ x y).re =
      (GeneralExterior.potential i t (X,y.val + decomposition w i (Y i) z t x y) -
       LateSlowPiece.stream s.M i.p t (X,y.val + Y i ((t,x),y))) / rate i t :=
  GeneralExteriorIdentity.real_part (p := params data w i) d b b.coefficients i rfl z
    (fun j => (b.join j).boundary) (fun j => (b.join j).late)
    hd' (w.trace i) (family d w i hy) rfl rfl he hρ ah az small σ x y
    (GeneralExteriorGraphs.graph_eval w i hy z σ x y)
    (GeneralExteriorGraphs.slow_eval w i hy σ x y)

abbrev localData (d : Fields s) (b : Clock s lo hi f) (i : GeneralInputs.Datum s) :=
  GeneralExteriorIdentity.localData d b i

def timeline :=
  SourceShearWindows.inverseClock (retime (hy.p i)) (b.joining i) (rate i)

def initialSlow :=
  LateSourceExteriorData.background (localData d b i)
    (SourceCouplingSlow.path (p₀ := retime (hy.p i)) P (show 1 ≤ m+2 by omega)
      (hy.u i) (timeline i hy))

theorem timeline_eq (t : Icc (StripSourceResidual.start (localData d b i)) 0) :
    (timeline i hy t).val = current b i t := by
  let p := retime (hy.p i)
  let v : p.I := ⟨current b i t,(b.join i).start.le.trans
    ((b.join i).late.rescale.back t.property).1,((b.join i).late.rescale.back t.property).2⟩
  exact congrArg Subtype.val (p.clamp_eq v)

theorem slow_value (t : Icc (StripSourceResidual.start (localData d b i)) 0) (x : ℝ) (y : ModeLeibniz.profile P.ε) :
    value (initialSlow d i hy t) x y = (Y i ((current b i t,x),y) : ℂ) := by
  refine (LateSourceExteriorData.slow_value (F := P) (p₀ := retime (hy.p i))
    (localData d b i) (show 1 ≤ m+2 by omega) (hy.witness i).result.solution.1
    (timeline i hy) t x y).trans ?_
  rw [timeline_eq d i hy t,(hy.witness i).graph]

theorem slow_integrable (t : Icc (StripSourceResidual.start (localData d b i)) 0) :
    Integrable (initialSlow d i hy t) mixed := by
  let p := retime (hy.p i)
  let h : 1 ≤ m+2 := by omega
  have hv := SlowSynthesis.raw_integrable (p := p) (hy.u i) (timeline i hy t)
  have hi : Integrable
      (SourceCouplingSlow.path (p₀ := retime (hy.p i)) P h (hy.u i) (timeline i hy) t) mixed :=
    Mixed.integrable_ofDensity_iff.mpr ((SourceShearWindows.slowMap P h).integrable_comp hv)
  let A := (StripSourceResidual.reindex (KernelProfile.both_eq P)).toContinuousLinearEquiv.toContinuousLinearMap
  exact A.integrable_comp hi

def slowPart (data : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (d : Fields s) (w : Waves P he b U D V N) (i : GeneralInputs.Datum s)
    (hy : Family P m K b Y) :
    Span (params data w i) → Coeff P :=
  initialSlow d i hy ∘ align (p := params data w i) rfl

def perturbed (data : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (d : Fields s) (w : Waves P he b U D V N) (i : GeneralInputs.Datum s)
    (hy : Family P m K b Y) :
    Span (params data w i) → Coeff P :=
  initial (p := params data w i) (F := P) (localData d b i) rfl (initialSlow d i hy) (atoms w i)

theorem slow_real :
    ∀ t, RealValued (F := P) (slowPart data d w i hy t) := by
  intro t x y
  change value (initialSlow d i hy (align (p := params data w i) rfl t)) x y =
    ((value (initialSlow d i hy (align (p := params data w i) rfl t)) x y).re : ℂ)
  rw [slow_value d i hy,Complex.ofReal_re]

theorem slow_shift (x : ℝ) (y : both P) :
    slow (slowPart data d w i hy) σ x y = Y i ((current b i σ,x),y) := by
  unfold slow slowPart StripSourceTransfer.shift
  rw [Function.comp_apply,slow_value d i hy,Complex.ofReal_re]
  rfl

theorem full_shift (x : ℝ) (y : both P) :
    displace (perturbed data d w i hy) z σ x y =
      decomposition w i (Y i) z (current b i σ) x y := by
  let t : Icc (StripSourceResidual.start (localData d b i)) 0 := align (p := params data w i) rfl σ
  have hi := slow_integrable d i hy t
  have hj := GeneralExteriorGraphs.travelling_integrable w i σ.property.2
  change (value (initialSlow d i hy t +
      StripSourceResidual.wave P (atoms w i σ)) x (face y)).re +
    (value (StripSourceTransfer.row z σ) x (face y)).re = _
  rw [StripSourceResidual.value_add hi hj,slow_value d i hy,
    GeneralExteriorGraphs.travelling_profile w i σ.property.2,StripSourceTransfer.row_value,
    decomposition,GeneralExteriorGraphs.late_clock w i σ,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re,← add_assoc]
  rfl

include hρ ah az small in
/-- Exactly the same exterior source is used for the comparison and for
the estimate of T₆, with both heights evaluated in the original domain. -/
theorem physical_eq :
    contribution d w i hy z hd' =
      LateSourceExterior.physical (localData d b i) (p := params data w i) rfl
        (GeneralExteriorIdentity.input d b i) (initialSlow d i hy) (atoms w i) z := by
  funext t x y
  rw [evaluation d w i hy z hd' hρ ah az small t]
  have ht := GeneralExteriorIdentity.aligned_eq (p := params data w i) (F := P)
    d b b.coefficients i rfl (slowPart data d w i hy) (perturbed data d w i hy) z
    (slow_real (data := data) d w i hy) t x y
  rw [full_shift d w i hy z t,slow_shift d w i hy t] at ht
  exact ht.symm

end Gsqg.GeneralExteriorActual
