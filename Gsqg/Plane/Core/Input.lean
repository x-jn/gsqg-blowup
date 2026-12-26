module

public import Gsqg.Plane.Core.Input.Assemble
public import Gsqg.Plane.Core.Input.Identity
public import Gsqg.Plane.Core.Input.Physical
public import Gsqg.GeneralInputsJets

/-!
# Continuous ordinary-strip data of a family of planar motions

The maps from the selected parameter space to the original compact
trial space and to the inverse motions may be restrictions. Their
joint continuity suffices to handle the full younger tail.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params Valid)
open Compactness (box)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

variable {s : Params} {a : StripSpace.Parameters} {n : ℕ}
  {X : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]

/-- Package the actual younger scalar and the given exterior field on
the physical family. The source is cut off only inside the construction. -/
theorem continuous_tail_input (hs : Valid s) (h : Box a)
    (hsmall : StripSource.Small a.enlarge s.C)
    (hl : s.l = a.L n) (h₁ : s.c₁ = a.c/2) (hL : 4 ≤ s.l)
    {p : ℝ} (hp : p ≤ 2)
    {ι : X → a.enlarge.space} (hι : Continuous ι)
    {v Φ Ψ : X → Velocity} (hf : ∀ x, Flow s.T (v x) (Φ x) (Ψ x))
    (hΨ : Joint s.T Ψ)
    {M : X → ℝ → Mat} {b : X → ℝ → ℝ} (F : ∀ x, Frame s.T (M x))
    (hm : ∀ x, LaterStretch.Member s.c s.C s.τ s.l s.Hp p (F x) (b x))
    (hM : Continuous fun z : X × s.I => M z.1 z.2)
    (hb : Continuous fun z : X × s.Ip => b z.1 z.2)
    {V : X × s.I → Point → Point}
    (hV : Continuous fun z : (X × s.I) × box s.R => V z.1 z.2)
    (hv : ∀ z, FieldOn s.α s.D s.CV s.d s.R (V z)) :
    ∃ u : C(X,GeneralInputs.Datum s), ∀ x,
      InputReads (u x) (M x) (b x) (F x) (fun t => V (x,t))
        (fun t => tailInput a n ι Ψ F (x,t)) :=
  continuous_input hs (hp.trans (le_trans (by norm_num : (2:ℝ) ≤ 4) hL)) F hm hM hb hV hv
    (tailInput.continuous h n hι hΨ hs.time.le F hM) (tailInput.even h n ι hf F)
    (tailInput.bound hs h hsmall hl h₁ hL hp ι Ψ F hm)

namespace InputReads

open StripProjection (coord within)

variable {u u' : GeneralInputs.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ} {F : Frame s.T M}
  {V : s.I → Point → Point} {θ : s.I → Field}

/-- All four physical paths, including the closed-square Gevrey
bounds for the given exterior field. -/
theorem physical (h : InputReads u M b F V θ) (hs : Valid s) :
    GeneralInputs.Physical s u.val.1 u.val.2.1 V u.θ :=
  (GeneralInputs.represents_iff hs _ _ _ _).mp ⟨u,rfl,rfl,rfl,h.field⟩

/-- This identifies every derivative in the stored tower at the
corners as well as at interior points. -/
theorem derivatives (h : InputReads u M b F V θ) (t : s.I) (w : List (Fin 2)) :
    EqOn (within s.R w (V t)) (coord (u.p t) (w.map StripProjection.axis)) (box s.R) := by
  refine EqOn.trans ?_ (StripProjection.within_eq s.R_pos (u.p t) w)
  induction w with
  | nil => exact (h.field t).symm
  | cons i w ih =>
    intro y hy
    simp only [within,fderivWithin_congr ih (ih hy)]

/-- The choices of representatives and the choice made when lifting
values to jets do not affect the selected datum. -/
theorem unique (h : InputReads u M b F V θ) (h' : InputReads u' M b F V θ) : u = u' := by
  refine GeneralInputs.Datum.ext (h.matrix.trans h'.matrix.symm)
    (h.reference.trans h'.reference.symm)
    (fun t => (h.field t).trans (h'.field t).symm) ?_
  exact ContinuousMap.ext fun t =>
    MeasureTheory.Lp.ext ((h.source t).trans (h'.source t).symm)

end InputReads

end Gsqg.Plane.Core
