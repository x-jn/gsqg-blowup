module

public import Gsqg.Plane.Torus.Flow
public import Gsqg.LocalTheory

/-!
# Displacement on the physical torus

Comparison with the zero solution bounds the absolute speed, including
the velocity of the moving center. The resulting displacement estimate
applies to every label of the lifted inverse flow.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Torus

variable {α S N M : ℝ} {F : Field} {θ : Path} {u : Velocity}

/-- The sup norm of the transported scalar controls the speed on the
entire periodic lift, including both endpoints of the closed slab. -/
theorem absolute_speed (ha : 0 < α) (hu : α < 1) (hM : ∀ x, ‖F x‖ ≤ M)
    (h : Gsqg.Solves α F S θ u) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    ‖u t x‖ ≤ HeatBound.operatorConstant α * M := by
  obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell x
  rw [h.velocityPeriodic t ht]
  have hb (y : Point) (_ : y ∈ cell) : |θ t y - 0| ≤ M := by
    rw [sub_zero, ← Real.norm_eq_abs, (lifted h).pullback (lifted_passive h) ht]
    exact hM _
  simpa only [sub_zero] using Uniqueness.velocity_bound (HeatBound.difference ha hu) h
    (Constant.solves_zero α S h.positive) ht M hb z hz

/-- The backward label lies within the distance traveled in time t. -/
theorem backward_distance (ha : 0 < α) (hu : α < 1) (hM : ∀ x, ‖F x‖ ≤ M)
    (h : Gsqg.Solves α F S θ u) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    ‖(lifted h).backward t x - x‖ ≤ HeatBound.operatorConstant α * M * t := by
  let w := lifted h
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => w.forward r (w.backward t x))
    (f' := fun r => u r (w.forward r (w.backward t x)))
    (C := HeatBound.operatorConstant α * M) (w.forward_trajectory _)
    (fun r hr => absolute_speed ha hu hM h r hr _) (left_mem_Icc.mpr h.positive.le) ht
  rw [w.forward_zero, id_eq, w.right_inverse t x, sub_zero, Real.norm_of_nonneg ht.1,
    norm_sub_rev] at he
  exact he

/-- The time-normalized motion has physical speed smaller by a factor N.
The estimate is independent of the spatial scale of the core. -/
theorem small_displacement (ha : 0 < α) (hu : α < 1) (hN : 0 < N)
    (hM : ∀ x, ‖F x‖ ≤ M) (h : Gsqg.Solves α F (S/N) θ u)
    (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    ‖(lifted (moving_time hN h)).backward t x - x‖ ≤
      HeatBound.operatorConstant α * M * S / N := by
  have hb (z : Point) : ‖(N⁻¹ • F) z‖ ≤ N⁻¹ * M := by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hN).le]
    exact mul_le_mul_of_nonneg_left (hM z) (inv_pos.mpr hN).le
  have hp := mul_nonneg (HeatBound.operatorConstant_nonneg hu)
    ((norm_nonneg _).trans (hb 0))
  refine (backward_distance ha hu hb (moving_time hN h) t ht x).trans ?_
  exact (mul_le_mul_of_nonneg_left ht.2 hp).trans_eq (by ring)

end Gsqg.Plane.Torus
