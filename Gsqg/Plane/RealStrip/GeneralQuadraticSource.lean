module

public import Gsqg.Plane.RealStrip.GeneralQuadratic
public import Gsqg.Plane.RealStrip.GeneralFrozenGraph
public import Gsqg.Plane.RealStrip.GeneralScale
public import Gsqg.Plane.RealStrip.ComparisonForcingQuadratic
public import Gsqg.Plane.RealStrip.LateSourceBridge

@[expose] public section

/-!
# The quadratic estimate for the real physical source

The finite graph and its slow background use the same cutoff.
The frozen subtraction uses the whole kernel at the terminal
frequency and the unchanged pair of signed waves.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralQuadratic
open Set MeasureTheory Filter
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (family assigned)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (model)
open Gsqg.Plane.RealStrip.GeneralScale (Data)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y)

theorem quadratic_family (V₀ V₁ : RealStrip.GeneralForcingFamily.Paths s) (x : Datum s) (hd : 8 ≤ s.d) :
    Potential.Quadratic (params A.scale.prepared w x) (w.trace x).κ
      (Gsqg.SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N)
      (RealStrip.LateSourceBridge.fields A.scale.prepared (w.trace x) hd (family w y V₀ V₁ x)) := by
  let r := A.scale.prepared
  let G := family w y V₀ V₁ x
  have hs := RealStrip.GeneralCoupling.stage A.scale.toData w y x
  obtain ⟨_,ht⟩ := RealStrip.GeneralCoupling.paid A.scale.toData w x
  refine RealStrip.ComparisonForcingQuadratic.paid (p := params r w x)
    (W := w.trace x) (u := G.slow) (e := G.ell) (v := G.tail)
    (G₀ := Gsqg.LateSourceLimit.frozenGraph G) (hd := hd)
    A.actual rfl A.scale.frequency rfl (Gsqg.LateClock.physical r (w.trace x))
    ht hs ?_ ?_ ?_ ?_ rfl
  · exact slow_coeff r w y x
  · exact leading_coeff r w x
  · exact tail_coeff r w x
  · intro t
    exact RealStrip.GeneralFrozenGraph.frozen_eq r w y V₀ V₁ x t (ht.1.inf t t.property)

theorem quadratic (h : Fields s) (x : Datum s) (hd : 8 ≤ s.d) :
    Potential.Quadratic (params A.scale.prepared w x) (w.trace x).κ
      (Gsqg.SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N)
      (RealStrip.LateSourceBridge.fields A.scale.prepared (w.trace x) hd (assigned w y h x)) :=
  quadratic_family A w y (RealStrip.GeneralExteriorIdentity.path b (model h).smooth)
    (RealStrip.GeneralExteriorIdentity.path b (model h)) x hd

end Gsqg.Plane.RealStrip.GeneralQuadratic
