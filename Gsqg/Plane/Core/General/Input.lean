module

public import Gsqg.Plane.Core.General.Input.Assemble
public import Gsqg.Plane.Core.General.Input.Physical
public import Gsqg.Plane.Core.General.Input.Velocity

/-!
# Four continuous physical inputs to the real ordinary strip

The offset changes the source evaluation point. Neither the fixed
rectangle nor the matrix time intervals depend on that offset.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Gsqg.Plane.Core.General

open MovingFrame
open Compactness (box)

set_option maxRecDepth 10000
set_option maxHeartbeats 700000

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
  {p : Plan} {a : StripSpace.Parameters}

theorem continuous_tail_input (hr : p.Ready a) (n : ℕ)
    {ι : X → Space p a} (hι : Continuous ι)
    {Ψ : X → Velocity} (hΨ : Joint p.T Ψ)
    {M : X → ℝ → Mat} {b : X → ℝ → ℝ} (F : ∀ x, Frame p.T (M x))
    (hm : ∀ x, LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) (F x) (b x))
    (hM : Continuous fun z : X × p.I => M z.1 z.2)
    (hb : Continuous fun z : X × (p.params a n).Ip => b z.1 z.2)
    {V : X × p.I → Point → Point}
    (hV : Continuous fun z : (X × p.I) × box (p.params a n).R => V z.1 z.2)
    (hv : ∀ z, FieldOn a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (V z)) :
    ∃ u : C(X,RealStrip.Datum (p.params a n)), ∀ x,
      InputReads (u x) (M x) (b x) (F x) (fun t => V (x,t))
        (fun t => tailInput n ι Ψ F (x,t)) := by
  exact continuous_input (hr.valid n)
    (show Scales.p p.b n ≤ (p.params a n).l from
      (hr.p_bound n).trans (le_trans (by norm_num : (2:ℝ) ≤ 4) (hr.scale_large n)))
    F hm hM hb hV hv (tailInput.continuous hr n hι hΨ F hM)
    (tailInput.bound hr n ι Ψ F hm)

end Gsqg.Plane.Core.General
