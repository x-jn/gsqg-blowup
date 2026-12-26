module

public import Gsqg.Plane.Exterior.Bootstrap
public import Gsqg.Plane.Exterior.CompactVelocity

/-!
# Smoothness and divergence of the exterior field

The compact part has a smooth velocity on the whole closed slab. Subtraction
from the physical velocity avoids differentiating the two exterior
convolutions at points of their support.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

variable {α R ε m l n k T D t : ℝ} {f g j : Data} {v Φ Ψ : Velocity}

theorem smooth_core (h : Core.Motion T v Φ Ψ) (f : Data) :
    ContDiffOn ℝ ∞ (fun p : Z => pull f (Ψ p.1 p.2)) (Slab T) :=
  (smooth_pull f).comp_contDiffOn h.backward

/-- Subtract the value at the actual trajectory in the compact contribution. -/
def relative_core (α : ℝ) (f : Data) (Ψ : Velocity) : Velocity :=
  fun t z => K α (pull f ∘ Ψ t) z - K α (pull f ∘ Ψ t) 0

theorem Inputs.inc_relative (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    inc α (carried f Ψ t) = relative_core α f Ψ t := by
  obtain ⟨θ,_,he⟩ := compact_schwartz (f := fun r => pull f ∘ Ψ r)
    h.flow.positive (smooth_core h.flow f) (a.confined ha hu w h)
  have hp : pull (θ t) = pull f ∘ Ψ t := he ht
  have hc : (θ t : E → ℝ) = carried f Ψ t := by
    funext y
    simpa only [pull, Function.comp_apply, L.apply_symm_apply, carried]
      using congrFun hp (L.symm y)
  funext z
  rw [← hc, inc_data ha hu, hp]
  rfl

theorem Inputs.relative_law (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    v t = relative_core α f Ψ t + exterior α g j Ψ t := by
  rw [h.split t ht, a.inc_relative ha hu w h t ht]

theorem Inputs.subtract (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    exterior α g j Ψ t = v t - relative_core α f Ψ t := by
  rw [a.relative_law ha hu w h t ht, add_sub_cancel_left]

theorem Inputs.smooth_relative (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) :
    ContDiffOn ℝ ∞ (relative_core α f Ψ).uncurry (Slab T) := by
  have hs := compact_smooth (f := fun r => pull f ∘ Ψ r) ha hu h.flow.positive
    (smooth_core h.flow f) (a.confined ha hu w h)
  have hz : ContDiffOn ℝ ∞ (fun p : Z => (p.1,(0:Point))) (Slab T) :=
    contDiffOn_fst.prodMk contDiffOn_const
  exact hs.sub (hs.comp hz (fun _ hp => ⟨hp.1,trivial⟩))

theorem Inputs.smooth (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) :
    ContDiffOn ℝ ∞ (exterior α g j Ψ).uncurry (Slab T) := by
  refine (h.flow.smooth.sub (a.smooth_relative ha hu w h)).congr ?_
  intro p hp
  exact congrFun (a.subtract ha hu w h p.1 hp.1) p.2

theorem Inputs.free (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) : DivergenceFree T (exterior α g j Ψ) := by
  intro t ht z
  have hs : ContDiff ℝ ∞ (relative_core α f Ψ t) :=
    (a.smooth_relative ha hu w h).comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)
  have hv : ContDiff ℝ ∞ (v t) :=
    h.flow.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)
  have hd := compact_div (f := fun r => pull f ∘ Ψ r) ha hu h.flow.positive
    (smooth_core h.flow f) (a.confined ha hu w h) t ht z
  rw [a.subtract ha hu w h t ht, fderiv_sub (hv.differentiable (by simp) z)
    (hs.differentiable (by simp) z)]
  unfold relative_core
  rw [fderiv_sub_const]
  let A := fderiv ℝ (v t) z
  let B := fderiv ℝ (K α (pull f ∘ Ψ t)) z
  change ((A (1,0)).1 - (B (1,0)).1) + ((A (0,1)).2 - (B (0,1)).2) = 0
  change (B (1,0)).1 + (B (0,1)).2 = 0 at hd
  have hv' : (A (1,0)).1 + (A (0,1)).2 = 0 := h.free t ht z
  rw [sub_add_sub_comm, hv', hd, sub_zero]

theorem core_even (q : Core.Flow T v Φ Ψ) (hf : Central f)
    (ht : t ∈ Icc 0 T) (z : Point) :
    (pull f ∘ Ψ t) (-z) = (pull f ∘ Ψ t) z := by
  have hi : Ψ t (-z) = -(Ψ t z) := by
    apply (q.left t ht).injective
    rw [q.forward_odd t ht, q.right t ht (-z), q.right t ht z]
  simp only [Function.comp_apply, pull, hi, map_neg, hf _]

theorem relative_core_of_even (α : ℝ) (q : Core.Flow T v Φ Ψ) (hf : Central f)
    (ht : t ∈ Icc 0 T) : relative_core α f Ψ t = K α (pull f ∘ Ψ t) := by
  funext z
  rw [relative_core,K_zero α (core_even q hf ht),sub_zero]

theorem Inputs.law (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (q : Core.Flow T v Φ Ψ) (hf : Central f)
    (t : ℝ) (ht : t ∈ Icc 0 T) : v t = K α (pull f ∘ Ψ t) + exterior α g j Ψ t := by
  rw [a.relative_law ha hu w h t ht, relative_core_of_even α q hf ht]

theorem Inputs.odd (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (q : Core.Flow T v Φ Ψ) (hf : Central f)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) :
    exterior α g j Ψ t (-z) = -(exterior α g j Ψ t z) := by
  rw [a.subtract ha hu w h t ht, relative_core_of_even α q hf ht,
    Pi.sub_apply,Pi.sub_apply,q.odd t ht,K_odd α (core_even q hf ht)]
  abel

end Gsqg.Plane.Exterior
