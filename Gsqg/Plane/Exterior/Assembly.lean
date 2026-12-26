module

public import Gsqg.Plane.Exterior.Joint
public import Gsqg.Plane.Exterior.Regularity
public import Gsqg.Plane.Local.FlowContinuity

/-!
# Insertion in a centrally symmetric exterior

A hypothetical extension for each initial parameter supplies a family of
physical flows. Continuous dependence concerns these actual flows on their
common slab. The exterior bounds are uniform over the family.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Exterior
open Local

variable {α R ε m l n k T D B C η : ℝ} {f g j : Data} {v Φ Ψ : Velocity}

theorem Inputs.background (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (hC : 1 ≤ C) (hA : SpatialEstimate α C)
    (hB : TemporalEstimate α B) (w : Tolerance α R ε D T η B)
    (h : Dynamics α T f g j v Φ Ψ) (q : Core.Flow T v Φ Ψ) (hf : Central f) :
    Core.Background C η T (exterior α g j Ψ) :=
  ⟨a.smooth ha hu w.toWindow h, a.odd ha hu w.toWindow h q hf,
    a.free ha hu w.toWindow h, a.field_bound ha hu w h, a.rate ha hu hB w h,
    a.analytic ha hu hC hA w h⟩

/-- The radius and tolerance have already been fixed when the two exterior
data are chosen. The universal claim concerns every individual closed
solution and does not assume any a priori common derivative bound. -/
theorem failed_trial (ha : 0 < α) (hu : α < 1)
    (hC : 1 ≤ C) (hA : SpatialEstimate α C) (hB : TemporalEstimate α B)
    (A : Core.EvenCore α C) (hr : 24*A.R ≤ R) (w : Tolerance α R ε D A.T A.η B)
    (G J : A.X → Data) (hg : Continuous G) (hj : Continuous J)
    (hG : ∀ x, Ready α R ε (G x)) (hJ : ∀ x, Ready α R ε (J x)) :
    ∃ x, ¬ ExistsThrough α (A.f x + G x + J x) A.T := by
  classical
  by_contra! he
  unfold ExistsThrough at he
  choose θ u h using he
  have hcont : Continuous fun x => A.f x + G x + J x := (A.continuous.add hg).add hj
  let p := fun x => physical ha hu (h x)
  let Ψ := fun x => (p x).backward
  have hq := fun x => physical_core_flow ha hu
    (central_sum (A.peak x).even (hG x).even (hJ x).even) (h x)
  have hd := fun x => physical_dynamics ha hu
    (A.peak x).even (hG x).even (hJ x).even (h x)
  have hi := fun x => inputs_of_ready A x hr (hG x) (hJ x)
  have hΨ : Core.Joint A.T Ψ := continuous_backward ha hu hcont h
  obtain ⟨hv,hm⟩ := joint_exterior ha hu w.toWindow hg hj hΨ hd hi
  apply A.impossible
  refine ⟨⟨fun x => pullVelocity (u x), fun x => exterior α (G x) (J x) (Ψ x),
    fun x => (p x).forward, Ψ, hq, ?_, ?_, hv,
    continuous_forward ha hu hcont h, hΨ, hm⟩⟩
  · intro x
    obtain ⟨_,_,_,_,a⟩ := hi x
    exact a.background ha hu hC hA hB w (hd x) (hq x) (A.peak x).even
  · intro x
    obtain ⟨_,_,_,_,a⟩ := hi x
    exact a.law ha hu w.toWindow (hd x) (hq x) (A.peak x).even

/-- The analytic constant is independent of the core parameters and
the exterior data. -/
theorem exists_transfer (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ Transfer α C := by
  obtain ⟨C,hC,hA⟩ := exists_spatial ha hu
  obtain ⟨B,_,hB⟩ := exists_temporal ha hu
  refine ⟨C,hC,?_⟩
  intro A
  obtain ⟨R₁,ε,D,hr,he,hw⟩ := choose_parameters (T := A.T) ha A.small.1 A.R B
  refine ⟨R₁,ε,hr,he,?_⟩
  intro R hR
  exact failed_trial ha hu hC hA hB A (hw R hR).1 (hw R hR).2

end Gsqg.Plane.Exterior
