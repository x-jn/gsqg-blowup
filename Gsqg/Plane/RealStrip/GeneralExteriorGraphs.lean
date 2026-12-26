module

public import Gsqg.GeneralExteriorGraphs
public import Gsqg.Plane.RealStrip.GeneralExteriorIdentity.Basic
public import Gsqg.Plane.RealStrip.GeneralEarlyModes
public import Gsqg.Plane.RealStrip.GeneralSlowPath
public import Gsqg.Plane.RealStrip.LateExteriorGraphs

@[expose] public section

/-!
# Reconstructing both arguments of the exterior potential

The wave pair and its tail are inherited from the selection at fixed
matrix and reference path. The slow trajectory and the real correction
are evaluated at the same time as these waves on the actual late slab.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralExteriorGraphs

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front both)
open VerticalJet (domain)
open StarProduct (synth)
open Mixed (mixed)
open Gsqg.LateExteriorGraphs (read read_eq read_raw in_bands)
open Gsqg.Plane.RealStrip.LateExteriorGraphs (correction)
open Gsqg.LateExteriorIdentity (face)
open LateQuadraticLimit (Input)
open GraphIncrement (profile)
open Gsqg.EarlySpectral (Scale)
open Gsqg.StripSourceTransfer (Span)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves start decomposition params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open ComparisonLateOn (Λ)
open TimeChange (clock physical)
open SlowFixedContinuous (retime forget_eq)
open Gsqg.SlowProjection (front project)

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000

variable {s : Params} {lo hi f U D V N K : ℝ} {m : ℕ}
  {P : Front} {he : P.ε ≤ 1/10} {b : Clock s lo hi f}
  (w : Waves P he b U D V N)
  (i : Datum s)
  (r : Scale s.Q) (hr : start b i ≤ r.val)

include hr in
theorem leading_eq (x : ℝ) (y : both P) :
    read P x r y ((w.leading_part.integrable i).toL1 (w.leading i)) =
      ((WaveVarying.ell (w.z i) r x y).re : ℂ) :=
  Gsqg.GeneralExteriorGraphs.leading_eq w.original (i.base b.valid) r hr x y

include hr in
theorem tail_eq (x : ℝ) (y : both P) :
    read P x r y ((w.tail_part.integrable i).toL1 (w.tail i)) =
      ((StripWaveTail.zeta w.tower s.L r x y).re : ℂ) :=
  Gsqg.GeneralExteriorGraphs.tail_eq w.original (i.base b.valid) r hr x y

variable {Y : Datum s → LevelGraph.Point → ℝ} (hy : Family P m K b Y)

def atTime (b : Clock s lo hi f) (i : Datum s)
    (r : Scale s.Q) : Icc 0 s.T :=
  SlowRetime.path b.coefficients.change (fun x => (b.join x).start.le) i r

include hr in
theorem time_eq :
    (atTime b i r).val = physical (b.joining i) s.T (rate i) r :=
  RealStrip.GeneralExteriorIdentity.inverse_eq b b.coefficients i r hr

theorem slow_eq (x : ℝ) (y : both P) :
    read P x r y ((hy.spectrum.represents.member i).toL1 (hy.fb i)) =
      (Y i ((atTime b i r,x),y) : ℂ) := by
  let h : 1 ≤ m + 2 := by omega
  let j := project (p := retime (hy.p i)) h (hy.u i)
  let t : (retime (hy.p i)).I := atTime b i r
  have he := SlowRetime.recover (p := retime (hy.p i)) (v := j) (forget_eq (p := retime (hy.p i)) j) t x
  have hf := SlowRetime.synthesis (SlowSpectral.density hy.p h hy.u i)
    (SlowRetime.path b.coefficients.change (fun x => (b.join x).start.le) i) r x
  rw [read_raw]
  refine (congrArg (fun v => profile v y) (hf.trans he)).trans ?_
  change Gsqg.SlowSymmetry.value (p := retime (hy.p i)) j t x y = _
  rw [(hy.witness i).graph]
  exact (Gsqg.SlowProjection.value_project (p := retime (hy.p i)) h (hy.u i) t x y).trans
    ((hy.witness i).result.solution.1.eq t x (in_bands y))

variable {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α P} {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {data : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}
  (z : Correction.Space P (params data w i))
  (σ : Span (params data w i))

def added (extra : Input (Scale s.Q) P.ε) :
    Input (Scale s.Q) P.ε :=
  (hy.spectrum.represents.member i).toL1 (hy.fb i) +
    (w.leading_part.integrable i).toL1 (w.leading i) +
    (w.tail_part.integrable i).toL1 (w.tail i) +
    extra

include hr in
theorem read_added (extra : Input (Scale s.Q) P.ε) (x : ℝ) (y : both P) :
    read P x r y (added w i hy extra) =
      (Y i ((atTime b i r,x),y) : ℂ) + ((WaveVarying.ell (w.z i) r x y).re : ℂ) +
        ((StripWaveTail.zeta w.tower s.L r x y).re : ℂ) +
        read P x r y extra := by
  rw [added,map_add,map_add,map_add,slow_eq i r hy,leading_eq w i r hr,tail_eq w i r hr]

def graph : Input (Scale s.Q) P.ε :=
  added w i hy ((RealStrip.LateSynthesis.integrable z).toL1 (RealStrip.LateSynthesis.U z))

def current (b : Clock s lo hi f) (i : Datum s) :=
  physical (b.joining i) s.T (rate i)

theorem late_clock :
    clock s.T (rate i) (current b i σ) = σ :=
  (b.join i).late.rescale.right σ.property

theorem no_clamp :
    (atTime b i ((params data w i).clamp σ)).val = current b i σ := by
  have h : start b i ≤ ((params data w i).clamp σ).val :=
    le_max_left _ _
  rw [time_eq i _ h,Gsqg.LateExteriorIdentity.clamp_val]
  rfl

theorem slow_eval (x : ℝ) (y : both P) :
    read (R := s.Q) P x ((params data w i).clamp σ) y ((hy.spectrum.represents.member i).toL1 (hy.fb i)) =
      (Y i ((current b i σ,x),y) : ℂ) := by
  have h := slow_eq i ((params data w i).clamp σ) hy x y
  rw [no_clamp w i σ] at h
  exact h

theorem graph_eval (x : ℝ) (y : both P) :
    read (R := s.Q) P x ((params data w i).clamp σ) y (graph (data := data) (P := P) (s := s) w i hy z) =
      (decomposition w i (Y i) z (current b i σ) x y : ℂ) := by
  let t : Scale s.Q := (params data w i).clamp σ
  let extra : Input (Scale s.Q) P.ε :=
    (RealStrip.LateSynthesis.integrable z).toL1 (RealStrip.LateSynthesis.U z)
  have h : start b i ≤ t.val := le_max_left _ _
  have hz : read P x t y extra =
      ((profile (synth mixed (RealStrip.LateSynthesis.row z σ) x) y).re : ℂ) := correction z x σ y
  have ht : (atTime b i t).val = current b i σ := no_clamp w i σ
  have hv : t.val = σ := Gsqg.LateExteriorIdentity.clamp_val σ
  refine (read_added w i t h hy extra x y).trans ?_
  rw [hz,ht,hv,decomposition,late_clock w i σ]
  simp only [Complex.ofReal_add]

theorem graph_synth (x : ℝ) (y : ℝ) (hy' : y ∈ domain P.ε) :
    profile (synth mixed (fun k => graph (data := data) (P := P) (s := s) w i hy z k ((params data w i).clamp σ)) x) y =
      (decomposition w i (Y i) z (current b i σ) x y : ℂ) := by
  let y' : both P := ⟨y,(Gsqg.SlowProjection.both_eq P).ge hy'⟩
  exact (read_eq (R := s.Q) x ((params data w i).clamp σ) y' (graph (data := data) w i hy z)).symm.trans
    (graph_eval w i hy z σ x y')

theorem slow_synth (x : ℝ) (y : ℝ) (hy' : y ∈ domain P.ε) :
    profile (synth mixed (fun k => (hy.spectrum.represents.member i).toL1 (hy.fb i) k
      ((params data w i).clamp σ)) x) y = (Y i ((current b i σ,x),y) : ℂ) := by
  let y' : both P := ⟨y,(Gsqg.SlowProjection.both_eq P).ge hy'⟩
  exact (read_eq (R := s.Q) x ((params data w i).clamp σ) y'
    ((hy.spectrum.represents.member i).toL1 (hy.fb i))).symm.trans (slow_eval w i hy σ x y')

section Travel

open Gsqg.StripSourceTransfer (re)
open StripSourceAverage (value)
open StripSourceResidual (wave)

theorem travelling_coeff (t k : ℝ) :
    wave P (SourceTail.travel (w.z i) s.L f
      (StripWaveTail.coeff w.tower) t) k =
      re P.ε (LateLeadingPiece.modesAt (w.z i) t k +
        EarlyWave.entry s.L f (StripWaveTail.coeff w.tower) t k) :=
  Gsqg.GeneralExteriorGraphs.travelling_coeff w.original (i.base b.valid) t k

def atoms (t : ℝ) := SourceTail.travel (w.z i) s.L f
    (StripWaveTail.coeff w.tower) t

theorem travelling_integrable {t : ℝ} (ht : t ≤ 0) :
    Integrable (wave P (atoms w i t)) mixed :=
  Gsqg.GeneralExteriorGraphs.travelling_integrable w.original (i.base b.valid) ht

theorem travelling_profile {t : ℝ} (ht : t ≤ 0) (x : ℝ) (y : both P) :
    value (wave P (atoms w i t)) x (face y) =
      ((WaveVarying.ell (w.z i) t x y).re +
        (StripWaveTail.zeta w.tower s.L t x y).re : ℝ) :=
  Gsqg.GeneralExteriorGraphs.travelling_profile w.original (i.base b.valid) ht x y

theorem travelling_real {t : ℝ} (ht : t ≤ 0) (x : ℝ) (y : ModeLeibniz.profile P.ε) :
    value (wave P (atoms w i t)) x y =
      ((value (wave P (atoms w i t)) x y).re : ℂ) :=
  Gsqg.GeneralExteriorGraphs.travelling_real w.original (i.base b.valid) ht x y

end Travel

end Gsqg.Plane.RealStrip.GeneralExteriorGraphs
