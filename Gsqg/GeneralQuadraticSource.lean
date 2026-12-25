module

public import Gsqg.GeneralQuadratic
public import Gsqg.GeneralFrozenGraph
public import Gsqg.GeneralScale
public import Gsqg.ComparisonForcingQuadratic
public import Gsqg.LateSourceBridge

@[expose] public section

/-!
# Quadratic estimates for the physical source in Proposition 5.1

Use the same cutoff for the finite graph and the slow graph, and
the whole kernel at the terminal frequency for the frozen subtraction.
Neither of the exterior paths enters this part of the source.
-/

noncomputable section
namespace Gsqg.GeneralQuadratic
open Set MeasureTheory Filter
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves params)
open GeneralSlowPath (Family)
open GeneralForcingFamily (Paths family assigned)
open GeneralExterior (Fields)
open GeneralExteriorIdentity (model)
open GeneralScale (Data)
open LateSourceBridge (fields)
open LateSourcePhysical (Potential)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y)

theorem quadratic_family (V₀ V₁ : Paths s) (x : GeneralInputs.Datum s) (hd : 8 ≤ s.d) :
    Potential.Quadratic (params A.scale.prepared w x) (w.trace x).κ
      (SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N)
      (fields A.scale.prepared (w.trace x) hd (family w y V₀ V₁ x)) := by
  let r := A.scale.prepared
  let G := family w y V₀ V₁ x
  have hs := GeneralCoupling.stage A.scale w y x
  obtain ⟨_,ht⟩ := GeneralCoupling.paid A.scale w x
  refine ComparisonForcingQuadratic.paid (p := params r w x)
    (W := w.trace x) (u := G.slow) (e := G.ell) (v := G.tail)
    (G₀ := LateSourceLimit.frozenGraph G) (hd := hd)
    A.actual rfl A.scale.frequency rfl (LateClock.physical r (w.trace x))
    ht hs ?_ ?_ ?_ ?_ rfl
  · exact slow_coeff r w y x
  · exact leading_coeff r w x
  · exact tail_coeff r w x
  · intro t
    exact GeneralFrozenGraph.frozen_eq r w y V₀ V₁ x t (ht.1.inf t t.property)

theorem quadratic (h : Fields s) (x : GeneralInputs.Datum s) (hd : 8 ≤ s.d) :
    Potential.Quadratic (params A.scale.prepared w x) (w.trace x).κ
      (SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N)
      (fields A.scale.prepared (w.trace x) hd (assigned w y h x)) :=
  quadratic_family A w y (GeneralExteriorIdentity.path b (model h).smooth)
    (GeneralExteriorIdentity.path b (model h)) x hd

end Gsqg.GeneralQuadratic
