module

public import Gsqg.Plane.RealStrip.GeneralExteriorActual.Evaluation
public import Gsqg.Plane.RealStrip.GeneralExteriorIdentity.Zero

@[expose] public section

/-!
# Exterior and linear terms at the comparison datum

The travelling rows determine the linear term. Erasing the exterior
fields preserves these rows and kills the exterior potential on every
corrected graph.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralExteriorActual

open scoped Gsqg.GraphFront
open Weighted (Front both)
open Gsqg.Plane.RealStrip.Correction (Space)
open Gsqg.LateSourceLimit (Wave Background)
open Gsqg.Plane.RealStrip.LateSourceRealizes (potential)
open Gsqg.Plane.RealStrip.LateSourceLimit (input)
open LateQuadraticLimit (backward)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open ComparisonLateOn (Λ)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)

set_option maxRecDepth 12000
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000

section Fixed

variable {F : Front} (p : LateSpace.Params) {α d T L l : ℝ}
  (ha : 0 < α) (hu : α < 1) (hd : 8 ≤ d) (w : Wave T p.Q L l)

private theorem linear_same (g h : Background p.Q F)
    (he : h.ell = g.ell) (ht : h.tail = g.tail) :
    (potential p ha hu hd w g).linear = (potential p ha hu hd w h).linear := by
  change Gsqg.LateLinearPotential.field p (Gsqg.LateSourceLimit.linear ha hu hd w g) =
    Gsqg.LateLinearPotential.field p (Gsqg.LateSourceLimit.linear ha hu hd w h)
  unfold Gsqg.LateSourceLimit.linear
  rw [he, ht]

private theorem exterior_zero (g : Background p.Q F) (z : Space F p)
    (hz : ∀ (Z V : LateExteriorLimit.Space p.I (both F)) (u : ℝ) (t : p.I) (y : both F),
      LateExteriorLimit.physical (F := F) g.P g.R Z V u t y = 0) :
    (potential p ha hu hd w g).exterior z = 0 := by
  funext t r y
  exact hz (backward (I := p.I) F (Gsqg.LateSourceLimit.graph g (input z)))
    (backward (I := p.I) F g.slow) r (p.clamp t) y

end Fixed

variable {s : Params} {lo hi f U D V N K : ℝ} {m : ℕ}
  {P : Front} {he : P.ε ≤ 1/10} {b : Clock s lo hi f}
  (d : Fields s) (w : Waves P he b U D V N) (i : Datum s)
  {Y : Datum s → LevelGraph.Point → ℝ} (hy : Family P m K b Y)
  {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α P}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {data : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}
  (z : Space P (params data w i)) (hd' : 8 ≤ s.d)

theorem linear_base :
    let j := ofSymmetric (i.base b.valid)
    (potential (F := P) (params data w i) ha hu hd' (w.trace i) (family d w i hy)).linear =
    (potential (F := P) (params data w j) ha hu hd' (w.trace j) (family d w j hy)).linear := by
  intro j
  have e := RealStrip.GeneralForcingFamily.assigned_base w hy d i
  exact linear_same (F := P) (params data w i) ha hu hd' (w.trace i)
    (family d w i hy) (family d w j hy) e.2.1 e.2.2.1

theorem contribution_base :
    contribution (data := data) d w (ofSymmetric (i.base b.valid)) hy z hd' = 0 := by
  let j := ofSymmetric (i.base b.valid)
  exact exterior_zero (F := P) (params data w j) ha hu hd' (w.trace j)
    (family d w j hy) z (RealStrip.GeneralExteriorIdentity.base_physical_zero (F := P) d b i)

end Gsqg.Plane.RealStrip.GeneralExteriorActual
