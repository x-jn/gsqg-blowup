module

public import Gsqg.Plane.Core.Input.Field
public import Gsqg.Plane.Core.Input.Read
public import Gsqg.Plane.Core.Input.Source

/-!
# Continuous inputs for the ordinary strip

The parameter space may be a closed family selected by any earlier
steps. The only parameter continuity required of the exterior field
on the square is continuity of its values.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Real

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params Paths Valid Admissible)
open Compactness (box rep rep_of_mem)
open StripProjection (coord)
open StripSource (region)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

variable {s : Params} {X : Type*} [TopologicalSpace X]
  [FirstCountableTopology X] [LocallyCompactSpace X]

theorem continuous_input (hs : Valid s)
    {p : ℝ} (hp : p ≤ s.l)
    {M : X → ℝ → Mat} {b : X → ℝ → ℝ} (F : ∀ x, Frame s.T (M x))
    (hm : ∀ x, LaterStretch.Member s.c s.C s.τ s.l s.Hp p (F x) (b x))
    (hM : Continuous fun z : X × s.I => M z.1 z.2)
    (hb : Continuous fun z : X × s.Ip => b z.1 z.2)
    {V : X × s.I → Point → Point}
    (hV : Continuous fun z : (X × s.I) × box s.R => V z.1 z.2)
    (hv : ∀ z, FieldOn s.α s.D s.CV s.d s.R (V z))
    {θ : X × s.I → Field}
    (hθ : Continuous (Function.uncurry θ))
    (he : ∀ z y, θ z (-y) = θ z y)
    (hθb : ∀ z y, |θ z y| ≤ exp (-(s.c₁*s.L))) :
    ∃ u : C(X,GeneralInputs.Datum s), ∀ x,
      InputReads (u x) (M x) (b x) (F x) (fun t => V (x,t)) (fun t => θ (x,t)) := by
  obtain ⟨P,hP⟩ := FieldOn.continuous_lift s.R_pos hv (fun z hz =>
    hV.comp (continuous_id.prodMk (continuous_const (y := (⟨z,hz⟩ : box s.R)))))
  obtain ⟨q,hq,hr,hq'⟩ := source_lift (s := s) hθ he hθb
  let m := (⟨_,hM⟩ : C(X × s.I,Mat)).curry
  let r := (⟨_,hb⟩ : C(X × s.Ip,ℝ)).curry
  let paths : X → Paths s := fun x => (m x,r x,P.curry x,q.curry x)
  have hp' : Continuous paths :=
    m.continuous.prodMk (r.continuous.prodMk (P.curry.continuous.prodMk q.curry.continuous))
  have hm' (x : X) : EqOn (rep (paths x).1) (M x) s.I := fun _ ht => rep_of_mem _ ht
  have hb' (x : X) : EqOn (rep (paths x).2.1) (b x) s.Ip := fun _ ht => rep_of_mem _ ht
  have ha (x : X) : Admissible s (paths x) :=
    input_admissible hs hp (hm x) (hm' x) (hb' x) (fun t => hr (x,t)) (fun t => hq' (x,t))
  refine ⟨⟨fun x => ⟨paths x,ha x⟩,hp'.subtype_mk ha⟩,fun x => ?_⟩
  exact InputReads.of_paths hs (F x) (hm' x) (hb' x) (fun t => hP (x,t)) (fun t => hq (x,t))

end Gsqg.Plane.Core
