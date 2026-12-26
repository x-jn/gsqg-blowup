module

public import Gsqg.Plane.Exterior.Joint
public import Gsqg.Plane.Exterior.Regularity
public import Gsqg.Plane.Exterior.GeneralInterface
public import Gsqg.Plane.Exterior.Moving

/-!
# Insertion along the true trajectory

A hypothetical extension for each initial parameter supplies a family of
moving frames. Continuous dependence concerns these actual flows on their
common slab. The exterior bounds are uniform over the family.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Exterior
open Local

variable {α R ε m l n k T D B C η : ℝ} {f g j : Data} {v Φ Ψ : Velocity}

theorem Inputs.general_background (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (hC : 1 ≤ C) (hA : SpatialEstimate α C)
    (hB : TemporalEstimate α B) (w : Tolerance α R ε D T η B)
    (h : Dynamics α T f g j v Φ Ψ) :
    Core.General.Background C η T (exterior α g j Ψ) :=
  ⟨a.smooth ha hu w.toWindow h,
    a.free ha hu w.toWindow h, a.field_bound ha hu w h, a.rate ha hu hB w h,
    a.analytic ha hu hC hA w h⟩

namespace General

theorem Ready.size (hg : Ready α R ε g) :
    ∃ m l, Size R m l g ∧ m ^ (1-α) * l ^ α ≤ ε := by
  obtain ⟨m,l,hm,hl,hb,hd,hε⟩ := hg.small
  exact ⟨m,l,⟨hm,hl,hg.plateau,hb,hd⟩,hε⟩

theorem inputs_of_ready {C : ℝ} (A : Core.General.Bundle α C) (x : A.X)
    (hr : 24*A.R ≤ R) (hg : Ready α R ε g) (hj : Ready α R ε j) :
    ∃ m l n k, Inputs α R ε (A.f x) g j m l n k := by
  obtain ⟨m,l,hg,he⟩ := hg.size
  obtain ⟨n,k,hj,he'⟩ := hj.size
  refine ⟨m,l,n,k,?_,?_,hg,hj,he,he'⟩
  · intro z
    rw [Real.norm_of_nonneg ((A.peak x).nonneg z)]
    rcases eq_or_ne z 0 with rfl | hn
    · exact (A.center x).2
    exact ((A.peak x).strict z hn).le.trans (A.center x).2
  · intro z hz
    have h : ‖z‖ < 3*A.R := lt_of_not_ge fun he => hz (A.support x z he)
    linarith

/-- The radius and tolerance have already been fixed when the two exterior
data are chosen. The universal claim concerns every individual closed
solution and does not assume any a priori common derivative bound. -/
theorem failed_trial (ha : 0 < α) (hu : α < 1)
    (hC : 1 ≤ C) (hA : SpatialEstimate α C) (hB : TemporalEstimate α B)
    (A : Core.General.Bundle α C) (hr : 24*A.R ≤ R) (w : Tolerance α R ε D A.T A.η B)
    (G J : A.X → Data) (hg : Continuous G) (hj : Continuous J)
    (hG : ∀ x, Ready α R ε (G x)) (hJ : ∀ x, Ready α R ε (J x)) :
    ∃ x, ¬ ExistsThrough α (A.f x + G x + J x) A.T := by
  classical
  by_contra! he
  unfold ExistsThrough at he
  choose θ u h using he
  have hcont : Continuous fun x => A.f x + G x + J x := (A.continuous.add hg).add hj
  let p := fun x => physical ha hu (h x)
  let Ψ := fun x => ((p x).move 0).backward
  have hd := fun x => moving_dynamics ha hu (h x)
  have hc := continuous_moving ha hu hcont h (a := fun _ => 0) continuous_const
  have hi := fun x => inputs_of_ready A x hr (hG x) (hJ x)
  have hΨ : Core.Joint A.T Ψ := hc.snd.snd
  obtain ⟨hv,hm⟩ := joint_exterior ha hu w.toWindow hg hj hΨ hd hi
  apply A.impossible
  refine ⟨⟨fun x => (p x).relative 0, fun x => exterior α (G x) (J x) (Ψ x),
    fun x => ((p x).move 0).forward, Ψ, fun x => (hd x).flow,
    fun x t _ => (p x).move_forward_zero 0 t, ?_, ?_, hv, hc.snd.fst, hΨ, hm⟩⟩
  · intro x
    obtain ⟨_,_,_,_,a⟩ := hi x
    exact a.general_background ha hu hC hA hB w (hd x)
  · intro x
    obtain ⟨_,_,_,_,a⟩ := hi x
    exact a.relative_law ha hu w.toWindow (hd x)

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

end General
end Gsqg.Plane.Exterior
