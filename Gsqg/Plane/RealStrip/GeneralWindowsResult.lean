module

public import Gsqg.Plane.RealStrip.GeneralWindowsSolution

@[expose] public section

/-!
# A common real strip family and its selected graph

All four paths and the competing corrections are tested with the same
physical source. The result is independent of how the source estimates
were obtained.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralWindowsProposition

open Filter
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves Correction)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralScale (Data)
open Gsqg.Plane.RealStrip.GeneralWindowsSolution (Solution)
open CriticalBand (Thin)

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s : Params} {lo f U D V N R Z C' : ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}

structure Result (s : Params) (F : Front) (he : F.ε ≤ 1/10)
    (lo f U D V N R Z C' : ℝ) (n₆ n₇ m : ℕ) where
  b : Clock s lo U f
  hf : Thin s.α F
  A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo s.c₁ s.CV s.CM n₆ n₇ m
  d : Fields s
  hd : 8 ≤ s.d
  w : Waves F he b U D V N
  K : ℝ
  nonneg : 0 ≤ K
  Y : Datum s → LevelGraph.Point → ℝ
  y : Family F m K b Y
  z : Correction A.scale.prepared w
  solution : Solution A w y d hd z

/-- The same forcing as in (st:src) is evaluated at the proposed
competitor. Uniqueness uses the closed-ball norm. -/
theorem Result.fixed_iff (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)
    (i : Datum s)
    (v : RealStrip.Correction.Space F (GeneralWaves.params h.A.scale.prepared h.w i)) :
    (‖v‖ ≤ LateContraction.ball s.Q ∧ RealStrip.Correction.rep v =ᵐ[Mixed.mixed]
      (h.A.scale.prepared.problem (h.w.trace i)).result
        (GeneralSolved.forcing h.A h.w h.y h.d h.hd i v)) ↔ v = h.z i := by
  refine ⟨h.solution.unique i v,?_⟩
  rintro rfl
  exact h.solution.fixed i

end Gsqg.Plane.RealStrip.GeneralWindowsProposition
