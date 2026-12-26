module

public import Gsqg.Plane.RealStrip.GeneralExteriorGraphs
public import Gsqg.Plane.RealStrip.GeneralExteriorIdentity
public import Gsqg.Plane.RealStrip.GeneralForcingFamily

@[expose] public section

/-!
# The exterior source on the selected real graph

The slow graph carries a Lebesgue density, the travelling wave
carries integer atoms, and the real correction uses the full mixed
measure. Their sum at the inverse time is precisely the displacement
used in the physical exterior estimate.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralExteriorActual

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front both)
open Gsqg.Plane.RealStrip.Correction (Space)
open Gsqg.StripSourceTransfer (Span)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves decomposition params)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open TimeChange (freq)
open ComparisonLateOn (Λ)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.LateSourceLimit (SmallAt AnalyticAt)
open Gsqg.Plane.RealStrip.LateSourceLimit (input)
open Gsqg.Plane.RealStrip.GeneralExteriorGraphs (current)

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

def family := RealStrip.GeneralForcingFamily.assigned w hy d i

variable (hd' : 8 ≤ s.d) {ρ C₁ C₂ : ℝ}
  (hρ : 0 < ρ)
  (ah : AnalyticAt ρ C₁ (family d w i hy))
  (az : Gsqg.LateRadiusLimit.Analytic ρ C₂ (input z))
  (small : SmallAt (w.trace i) (family d w i hy) (input z))
  (σ : Span (params data w i))

def contribution :=
  (RealStrip.LateSourceRealizes.potential (F := P) (params data w i) ha hu hd' (w.trace i)
    (family d w i hy)).exterior z

include hρ ah az small in
theorem evaluation (x : ℝ) (y : both P) :
    contribution (data := data) d w i hy z hd' σ x y =
      LateExteriorSpectrum.exterior (RealStrip.GeneralExteriorIdentity.model d) b.coefficients
        (fun i => (b.mem i).1) i ((params data w i).clamp σ)
        x y (decomposition w i (Y i) z (current b i σ) x y)
        (Y i ((current b i σ,x),y)) :=
  RealStrip.GeneralExteriorIdentity.evaluation (F := P) (p := params data w i) d b b.coefficients i z
    (fun j => (b.join j).boundary) (fun j => (b.join j).late)
    hd' (w.trace i) (family d w i hy) rfl rfl he hρ ah az small σ x y
    (RealStrip.GeneralExteriorGraphs.graph_eval (data := data) w i hy z σ x y)
    (RealStrip.GeneralExteriorGraphs.slow_eval (data := data) w i hy σ x y)

include hρ ah az small in
theorem real_part (x : ℝ) (y : both P) :
    let t := current b i σ
    let X := x / freq f s.T i.frame.g t
    (contribution (data := data) d w i hy z hd' σ x y).re =
      (RealStrip.GeneralExterior.potential i t (X,y.val + decomposition w i (Y i) z t x y) -
       RealStrip.LateSlowPiece.stream s.M i.p t (X,y.val + Y i ((t,x),y))) / rate i t :=
  RealStrip.GeneralExteriorIdentity.real_part (F := P) (p := params data w i) d b b.coefficients i rfl z
    (fun j => (b.join j).boundary) (fun j => (b.join j).late)
    hd' (w.trace i) (family d w i hy) rfl rfl he hρ ah az small σ x y
    (RealStrip.GeneralExteriorGraphs.graph_eval (data := data) w i hy z σ x y)
    (RealStrip.GeneralExteriorGraphs.slow_eval (data := data) w i hy σ x y)

end Gsqg.Plane.RealStrip.GeneralExteriorActual
