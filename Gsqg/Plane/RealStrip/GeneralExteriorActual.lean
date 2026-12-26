module

public import Gsqg.Plane.RealStrip.GeneralExteriorActual.Evaluation
public import Gsqg.Plane.RealStrip.LateSourceExteriorData

@[expose] public section

/-!
# Matching the actual exterior potential to the source estimate

The estimate uses the physical slow coefficient and the two travelling
atoms. Identify the two real displacements at the same inverse time
before passing to the horizontal increments.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralExteriorActual

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front both)
open Mixed (mixed)
open Gsqg.Plane.RealStrip.LateExteriorIdentity (face displace slow)
open Gsqg.Plane.RealStrip.Correction (Space)
open Gsqg.StripSourceTransfer (Span Coeff initial align RealValued)
open StripSourceAverage (value)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves decomposition params)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open SlowFixedContinuous (retime)
open ComparisonLateOn (Λ)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.LateSourceLimit (SmallAt AnalyticAt)
open Gsqg.Plane.RealStrip.LateSourceLimit (input)
open Gsqg.Plane.RealStrip.GeneralExteriorGraphs (current atoms)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N K : ℝ} {m : ℕ}
  {P : Front} {he : P.ε ≤ 1/10} {b : Clock s lo hi f}
  (d : Fields s) (w : Waves P he b U D V N) (i : Datum s)
  {Y : Datum s → LevelGraph.Point → ℝ} (hy : Family P m K b Y)
  {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α P}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {data : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}
  (z : Space P (params data w i))

variable (hd' : 8 ≤ s.d) {ρ C₁ C₂ : ℝ}
  (hρ : 0 < ρ)
  (ah : AnalyticAt ρ C₁ (family d w i hy))
  (az : Gsqg.LateRadiusLimit.Analytic ρ C₂ (input z))
  (small : SmallAt (w.trace i) (family d w i hy) (input z))
  (σ : Span (params data w i))

abbrev localData (d : Fields s) (b : Clock s lo hi f) (i : Datum s) :=
  RealStrip.GeneralExteriorIdentity.localData d b i

def timeline :=
  Gsqg.SourceShearWindows.inverseClock (retime (hy.p i)) (b.joining i) (rate i)

def initialSlow :=
  RealStrip.LateSourceExteriorData.background (localData d b i)
    (Gsqg.SourceCouplingSlow.path (p₀ := retime (hy.p i)) P (show 1 ≤ m+2 by omega)
      (hy.u i) (timeline i hy))

theorem timeline_eq (t : Icc (StripSourceResidual.start (localData d b i)) 0) :
    (timeline i hy t).val = current b i t := by
  let p := retime (hy.p i)
  let v : p.I := ⟨current b i t,(b.join i).start.le.trans
    ((b.join i).late.rescale.back t.property).1,((b.join i).late.rescale.back t.property).2⟩
  exact congrArg Subtype.val (p.clamp_eq v)

theorem slow_value (t : Icc (StripSourceResidual.start (localData d b i)) 0) (x : ℝ) (y : ModeLeibniz.profile P.ε) :
    value (initialSlow d i hy t) x y = (Y i ((current b i t,x),y) : ℂ) := by
  refine (RealStrip.LateSourceExteriorData.slow_value (F := P) (p₀ := retime (hy.p i))
    (localData d b i) (show 1 ≤ m+2 by omega) (hy.witness i).result.solution.1
    (timeline i hy) t x y).trans ?_
  rw [timeline_eq d i hy t,(hy.witness i).graph]

theorem slow_integrable (t : Icc (StripSourceResidual.start (localData d b i)) 0) :
    Integrable (initialSlow d i hy t) mixed := by
  let p := retime (hy.p i)
  let h : 1 ≤ m+2 := by omega
  have hv := SlowSynthesis.raw_integrable (p := p) (hy.u i) (timeline i hy t)
  have hi : Integrable
      (Gsqg.SourceCouplingSlow.path (p₀ := retime (hy.p i)) P h (hy.u i) (timeline i hy) t) mixed :=
    Mixed.integrable_ofDensity_iff.mpr ((Gsqg.SourceShearWindows.slowMap P h).integrable_comp hv)
  let A := (StripSourceResidual.reindex (KernelProfile.both_eq P)).toContinuousLinearEquiv.toContinuousLinearMap
  exact A.integrable_comp hi

def slowPart (data : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (d : Fields s) (w : Waves P he b U D V N) (i : Datum s)
    (hy : Family P m K b Y) :
    Span (params data w i) → Coeff P :=
  initialSlow d i hy ∘ align (p := params data w i) rfl

def perturbed (data : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (d : Fields s) (w : Waves P he b U D V N) (i : Datum s)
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
  unfold slow slowPart Gsqg.StripSourceTransfer.shift
  rw [Function.comp_apply,slow_value d i hy,Complex.ofReal_re]
  rfl

theorem full_shift (x : ℝ) (y : both P) :
    displace (perturbed data d w i hy) z σ x y =
      decomposition w i (Y i) z (current b i σ) x y := by
  let t : Icc (StripSourceResidual.start (localData d b i)) 0 := align (p := params data w i) rfl σ
  have hi := slow_integrable d i hy t
  have hj := RealStrip.GeneralExteriorGraphs.travelling_integrable w i σ.property.2
  change (value (initialSlow d i hy t +
      StripSourceResidual.wave P (atoms w i σ)) x (face y)).re +
    (value (RealStrip.StripSourceTransfer.row z σ) x (face y)).re = _
  rw [StripSourceResidual.value_add hi hj,slow_value d i hy,
    RealStrip.GeneralExteriorGraphs.travelling_profile w i σ.property.2,RealStrip.StripSourceTransfer.row_value,
    decomposition,RealStrip.GeneralExteriorGraphs.late_clock (data := data) w i σ,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re,← add_assoc]
  rfl

include hρ ah az small in
/-- Exactly the same exterior source is used for the comparison and for
the estimate of T₆, with both heights evaluated in the original domain. -/
theorem physical_eq :
    contribution (data := data) d w i hy z hd' =
      RealStrip.LateSourceExterior.physical (F := P) (localData d b i) (p := params data w i) rfl
        (RealStrip.GeneralExteriorIdentity.input d b i) (initialSlow d i hy) (atoms w i) z := by
  funext t x y
  rw [evaluation (data := data) d w i hy z hd' hρ ah az small t]
  have ht := RealStrip.GeneralExteriorIdentity.aligned_eq (p := params data w i) (F := P)
    d b b.coefficients i rfl (slowPart data d w i hy) (perturbed data d w i hy) z
    (slow_real (data := data) d w i hy) t x y
  rw [full_shift (data := data) d w i hy z t,slow_shift (data := data) d w i hy t] at ht
  exact ht.symm

end Gsqg.Plane.RealStrip.GeneralExteriorActual
