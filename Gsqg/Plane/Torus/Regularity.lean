module

public import Gsqg.Plane.Torus.Basic

/-!
# Smoothness and divergence of the rescaled exterior field
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Real ENNReal ContDiff Topology

namespace Gsqg.Plane.Torus

open Local Exterior

variable {α δ R ε m l n k T D B C η t s : ℝ} {f : Data} {p g j a : E → ℝ}
  {v Φ Ψ : Velocity}

theorem Initial.confined (a : Initial α δ R ε f p g j m l n k)
    (w : Window α R ε D T) (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) (hx : R/2 < ‖x‖) :
    (pull f ∘ Ψ t) x = 0 := by
  have he := core_confined h.flow w.radius w.positive.le ht (w.restrict ht)
    (fun r hr => b.drift r (Icc_subset_Icc_right ht.2 hr)) a.support (L x)
  rw [L.symm_apply_apply] at he
  by_contra hn
  exact (not_le.mpr hx) (he (by simpa only [carried, L.symm_apply_apply,
    Function.comp_apply, pull, ne_eq] using hn))

/-- The whole periodization is split only after its velocity is centered. -/
theorem Initial.split_core (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1)
    (h : Evolution α δ T p g j v Φ Ψ) (ht : t ∈ Icc 0 T) :
    increment α p Ψ t =
      inc α (carried f Ψ t) + increment α (p - (f : E → ℝ)) Ψ t := by
  have hΨ : ContDiff ℝ ∞ (Ψ t) :=
    h.flow.backward.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht,trivial⟩)
  have hm : Measurable (carry (p - (f : E → ℝ)) Ψ t) :=
    ((a.continuous.sub f.continuous).comp
      (L.continuous.comp (hΨ.continuous.comp L.symm.continuous))).measurable
  have hb (y : E) : ‖carry (p - (f : E → ℝ)) Ψ t y‖ ≤ 4 :=
    (norm_sub_le _ _).trans ((add_le_add (a.bound _) (a.core _)).trans (by norm_num))
  have he : carry p Ψ t = carried f Ψ t + carry (p - (f : E → ℝ)) Ψ t := by
    funext y
    simp [carry,carried]
  simp only [increment, he, inc_add ha hu (carried_smooth h.flow ht f).continuous.measurable hm
    (fun y => a.core (L (Ψ t (L.symm y)))) hb]


theorem Initial.inc_relative (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    inc α (carried f Ψ t) = relative_core α f Ψ t := by
  obtain ⟨θ,_,he⟩ := compact_schwartz (f := fun r => pull f ∘ Ψ r)
    h.flow.positive (smooth_core h.flow f) (a.confined w h b)
  have hp : pull (θ t) = pull f ∘ Ψ t := he ht
  have hc : (θ t : E → ℝ) = carried f Ψ t := by
    funext y
    simpa only [pull, Function.comp_apply, L.apply_symm_apply, carried]
      using congrFun hp (L.symm y)
  funext z
  rw [← hc, inc_data ha hu, hp]
  rfl

theorem Initial.relative_law (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    v t = relative_core α f Ψ t + outside α f p g j Ψ t := by
  simp only [h.split t ht, a.split_core ha hu h ht, a.inc_relative ha hu w h b t ht,
    add_assoc, outside]

theorem Initial.subtract (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    outside α f p g j Ψ t = v t - relative_core α f Ψ t := by
  rw [a.relative_law ha hu w h b t ht, add_sub_cancel_left]

theorem Initial.smooth_relative (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) :
    ContDiffOn ℝ ∞ (relative_core α f Ψ).uncurry (Slab T) := by
  have hs := compact_smooth (f := fun r => pull f ∘ Ψ r) ha hu h.flow.positive
    (smooth_core h.flow f) (a.confined w h b)
  have hz : ContDiffOn ℝ ∞ (fun p : Z => (p.1,(0:Point))) (Slab T) :=
    contDiffOn_fst.prodMk contDiffOn_const
  exact hs.sub (hs.comp hz (fun _ hp => ⟨hp.1,trivial⟩))

theorem Initial.smooth (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) :
    ContDiffOn ℝ ∞ (outside α f p g j Ψ).uncurry (Slab T) := by
  refine (h.flow.smooth.sub (a.smooth_relative ha hu w h b)).congr ?_
  intro p hp
  exact congrFun (a.subtract ha hu w h b p.1 hp.1) p.2

theorem Initial.free (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) : DivergenceFree T (outside α f p g j Ψ) := by
  intro t ht z
  have hs : ContDiff ℝ ∞ (relative_core α f Ψ t) :=
    (a.smooth_relative ha hu w h b).comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)
  have hv : ContDiff ℝ ∞ (v t) :=
    h.flow.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)
  have hd := compact_div (f := fun r => pull f ∘ Ψ r) ha hu h.flow.positive
    (smooth_core h.flow f) (a.confined w h b) t ht z
  rw [a.subtract ha hu w h b t ht, fderiv_sub (hv.differentiable (by simp) z)
    (hs.differentiable (by simp) z)]
  unfold relative_core
  rw [fderiv_sub_const]
  let A := fderiv ℝ (v t) z
  let B := fderiv ℝ (K α (pull f ∘ Ψ t)) z
  change ((A (1,0)).1 - (B (1,0)).1) + ((A (0,1)).2 - (B (0,1)).2) = 0
  change (B (1,0)).1 + (B (0,1)).2 = 0 at hd
  have hv' : (A (1,0)).1 + (A (0,1)).2 = 0 := h.free t ht z
  rw [sub_add_sub_comm, hv', hd, sub_zero]

theorem Initial.law (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) (q : Core.Flow T v Φ Ψ) (hf : Central f)
    (t : ℝ) (ht : t ∈ Icc 0 T) : v t = K α (pull f ∘ Ψ t) + outside α f p g j Ψ t := by
  rw [a.relative_law ha hu w h b t ht, relative_core_of_even α q hf ht]

theorem Initial.odd (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) (q : Core.Flow T v Φ Ψ) (hf : Central f)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) :
    outside α f p g j Ψ t (-z) = -(outside α f p g j Ψ t z) := by
  rw [a.subtract ha hu w h b t ht, relative_core_of_even α q hf ht,
    Pi.sub_apply,Pi.sub_apply,q.odd t ht,K_odd α (core_even q hf ht)]
  abel

end Gsqg.Plane.Torus
