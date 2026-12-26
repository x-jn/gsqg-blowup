module

public import Gsqg.Plane.Core.General.Basic

/-!
# The material point follows from the centered equation

A complete differentiable motion whose velocity vanishes at the
origin fixes that point. Differentiate its inverse along the
trajectory through the origin at each time. This avoids imposing a
global spatial Lipschitz constant on the background.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core

variable {T α C η : ℝ} {v Φ Ψ V : Velocity} {f : Field}

theorem Motion.fixed_origin (h : Motion T v Φ Ψ) (hv : ∀ t ∈ Icc 0 T, v t 0 = 0) :
    ∀ t ∈ Icc 0 T, Φ t 0 = 0 := by
  have hzero : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr h.positive.le
  let D := fderivWithin ℝ Ψ.uncurry (Local.Slab T)
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) :
      HasFDerivWithinAt Ψ.uncurry (D (t,z)) (Local.Slab T) (t,z) :=
    (h.backward.differentiableOn (by simp) _ ⟨ht,trivial⟩).hasFDerivWithinAt
  have material (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) :
      D (t,Φ t z) (1,v t (Φ t z)) = 0 := by
    have hp : HasDerivWithinAt (fun s => Ψ s (Φ s z))
        (D (t,Φ t z) (1,v t (Φ t z))) (Icc 0 T) t :=
      (hD t ht (Φ t z)).comp_hasDerivWithinAt (l := Ψ.uncurry) (l' := D (t,Φ t z))
        (t := Local.Slab T) t ((hasDerivWithinAt_id t (Icc 0 T)).prodMk (h.trajectory z t ht))
        (fun _ hs => ⟨hs,trivial⟩)
    have hc : HasDerivWithinAt (fun s => Ψ s (Φ s z)) 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) z).congr_of_mem (fun s hs => h.left s hs z) ht
    exact (hp.derivWithin (uniqueDiffOn_Icc h.positive t ht)).symm.trans
      (hc.derivWithin (uniqueDiffOn_Icc h.positive t ht))
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => Ψ s 0) 0 (Icc 0 T) t := by
    have he := material t ht (Ψ t 0)
    rw [h.right t ht 0,hv t ht] at he
    have hc : HasDerivWithinAt (fun s => Ψ s 0) (D (t,0) (1,0)) (Icc 0 T) t :=
      (hD t ht 0).comp_hasDerivWithinAt (l := Ψ.uncurry) (l' := D (t,0))
        (t := Local.Slab T) t ((hasDerivWithinAt_id t (Icc 0 T)).prodMk
          (hasDerivWithinAt_const t (Icc 0 T) (0:Point))) (fun _ hs => ⟨hs,trivial⟩)
    exact hc.congr_deriv he
  intro t ht
  have hc := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Ψ s 0) (f' := fun _ => (0 : Point)) (C := 0) hd (by simp) hzero ht
  have h₀ : Ψ 0 0 = 0 := by simpa only [h.initial,id_eq] using h.left 0 hzero 0
  have ht' : Ψ t 0 = 0 := by
    rw [zero_mul,norm_le_zero_iff,sub_eq_zero,h₀] at hc
    exact hc
  simpa only [ht'] using h.right t ht 0

theorem Motion.fixed_of_law (h : Motion T v Φ Ψ) (hV : General.Background C η T V)
    (hl : ∀ t ∈ Icc 0 T, v t = relativeK α (f ∘ Ψ t) + V t) :
    ∀ t ∈ Icc 0 T, Φ t 0 = 0 := by
  apply h.fixed_origin
  intro t ht
  rw [hl t ht,Pi.add_apply,relativeK_zero,zero_add]
  have hb := hV.small t ht 0
  rwa [norm_zero,mul_zero,norm_le_zero_iff] at hb

/-- An obstruction expressed solely in terms of the physical and
external fields and their motions. No fixed-point condition on the
origin has to be supplied. -/
theorem General.Bundle.no_flow (b : General.Bundle α C)
    (v V Φ Ψ : b.X → Velocity) (hm : ∀ x, Motion b.T (v x) (Φ x) (Ψ x))
    (hb : ∀ x, General.Background C b.η b.T (V x))
    (hl : ∀ x, ∀ t ∈ Icc 0 b.T, v x t = relativeK α (Local.pull (b.f x) ∘ Ψ x t) + V x t)
    (hV : Joint b.T V) (hΦ : Joint b.T Φ) (hΨ : Joint b.T Ψ)
    (hD : Continuous fun p : b.X × Icc (0 : ℝ) b.T => fderiv ℝ (V p.1 p.2.val) 0) :
    False :=
  b.impossible ⟨⟨v,V,Φ,Ψ,hm,fun x => (hm x).fixed_of_law (hb x) (hl x),hb,hl,hV,hΦ,hΨ,hD⟩⟩

end Gsqg.Plane.Core
