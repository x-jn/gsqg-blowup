module

public import Gsqg.Plane.RealStrip.GeneralSource
public import Gsqg.Plane.RealStrip.GeneralTransport.Mixed

@[expose] public section

/-! # Comparison of the two assigned shear potentials -/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSource

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Correction (Space)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}

/-- The physical shear is compared at a common correction. In particular
the zero-exterior datum changes neither wave nor coefficient clock. -/
theorem compare {n : ℕ}
    (A : Gsqg.ComparisonSourceScale.Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo B s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : GeneralExterior.Fields s)
    (x : Datum s) (hd : 8 ≤ s.d)
    (hc : GeneralTransport.Mixed F s.α s.C U lo s.c₀ V N n₆ n₇ n s.l)
    (z : Space F (params A.prepared w x)) (hz : ‖z‖ ≤ LateContraction.ball s.Q) :
    let x₀ := ofSymmetric (x.base b.valid)
    LateSourceMixed.Piece (params A.prepared w x) (w.trace x).κ
      ((LateSourceBridge.fields A.prepared (w.trace x) hd (assigned w y h x)).shear z -
       (show Gsqg.LateSourceScale.Field F (params A.prepared w x) from
          (LateSourceBridge.fields A.prepared (w.trace x₀) hd (assigned w y h x₀)).shear z))
      (s.Q^n * StripTimes.epsilon s.l^3) := by
  intro x₀
  change LateSourceMixed.Piece _ _
    (GeneralShearPhysical.chosen A.prepared w y x z -
      (show Gsqg.LateSourceScale.Field F (params A.prepared w x) from
        GeneralShearPhysical.chosen A.prepared w y x₀ z)) _
  rw [GeneralShearPhysical.formula A.prepared w y x,
    GeneralShearPhysical.formula A.prepared w y x₀]
  exact GeneralTransport.mixed_price w x A y hc z hz

end Gsqg.Plane.RealStrip.GeneralSource
