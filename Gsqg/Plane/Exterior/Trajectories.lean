module

public import Gsqg.Transport
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Separation of the core and the exterior along trajectories

A linear growth estimate controls the displacement of every trajectory.
For an inverse distance bound with one exterior endpoint, we only need
the spatial Lipschitz estimate on pairs of points in the exterior.
-/

@[expose] public section
noncomputable section
namespace Gsqg.Plane.Exterior

open Set

variable {R D S : ℝ} {v : Velocity} {X Y : ℝ → Point}

/-- Compare a path to its value at any time on the slab. We allow `R = 0`
to apply the same argument to a difference of exterior trajectories. -/
private theorem path_displacement {a b : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hab : a ≤ b)
    (hsmall : D * (b - a) ≤ 1 / 128) {f f' : ℝ → Point}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, ‖f' t‖ ≤ D * (R + ‖f t‖))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖f t - f s‖ ≤ 2 * D * (R + ‖f s‖) * |t - s| := by
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨a, left_mem_Icc.mpr hab⟩)
    (HasDerivWithinAt.continuousOn hf).norm
  have hbound (u : ℝ) (hu : u ∈ Icc a b) : ‖f' u‖ ≤ D * (R + ‖f r‖) :=
    (hb u hu).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmax hu)) hD)
  have hmv (u : ℝ) (hu : u ∈ Icc a b) :
      ‖f u - f s‖ ≤ D * (R + ‖f r‖) * |u - s| := by
    rw [← Real.norm_eq_abs]
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound hs hu
  have hdist : |r - s| ≤ b - a :=
    abs_le.mpr ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩
  have hhalf : D * |r - s| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hdist hD).trans (hsmall.trans (by norm_num))
  have htop : R + ‖f r‖ ≤ 2 * (R + ‖f s‖) := by
    have hp := mul_le_mul_of_nonneg_right hhalf (add_nonneg hR (norm_nonneg (f r)))
    linarith only [hp, hmv r hr, norm_sub_norm_le (f r) (f s)]
  refine (hmv t ht).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left htop hD]

private theorem short_inverse_along (hD : 0 ≤ D) (hX : Transport.Trajectory S v X)
    (hY : Transport.Trajectory S v Y) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (hst : s ≤ t) (hsmall : D * (t - s) ≤ 1 / 128)
    (hLip : ∀ r ∈ Icc s t, ‖v r (X r) - v r (Y r)‖ ≤ D * ‖X r - Y r‖) :
    ‖X s - Y s‖ ≤ 2 * ‖X t - Y t‖ := by
  have hsub : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs.1 ht.2
  have hd (r : ℝ) (hr : r ∈ Icc s t) :
      HasDerivWithinAt (fun u => X u - Y u) (v r (X r) - v r (Y r)) (Icc s t) r :=
    ((hX r (hsub hr)).sub (hY r (hsub hr))).mono hsub
  have h := path_displacement (R := 0) le_rfl hD hst hsmall
    (f := fun r => X r - Y r) (f' := fun r => v r (X r) - v r (Y r))
    hd (by simpa only [zero_add] using hLip) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  have hp := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (X t - Y t))
  linarith only [hp, h, norm_nonneg (X t - Y t),
    norm_sub_norm_le (X s - Y s) (X t - Y t)]

/-- On short subintervals the full spatial Lipschitz bound suffices. -/
theorem short_inverse (hD : 0 ≤ D) (hX : Transport.Trajectory S v X)
    (hY : Transport.Trajectory S v Y)
    (hLip : ∀ t ∈ Icc 0 S, ∀ x y, ‖v t x - v t y‖ ≤ D * ‖x - y‖)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (hst : s ≤ t)
    (hsmall : D * (t - s) ≤ 1 / 128) :
    ‖X s - Y s‖ ≤ 2 * ‖X t - Y t‖ :=
  short_inverse_along hD hX hY hs ht hst hsmall fun r hr =>
    hLip r (Icc_subset_Icc hs.1 ht.2 hr) (X r) (Y r)

variable (hR : 0 < R) (hD : 0 ≤ D) (hS : 0 ≤ S) (hsmall : D * S ≤ 1 / 128)
  (hv : ∀ t ∈ Icc 0 S, ∀ z, ‖v t z‖ ≤ D * (R + ‖z‖))
  (hX : Transport.Trajectory S v X)

include hR hD hS hsmall hv hX

theorem trajectory_displacement {t s : ℝ} (ht : t ∈ Icc 0 S) (hs : s ∈ Icc 0 S) :
    ‖X t - X s‖ ≤ 2 * D * (R + ‖X s‖) * |t - s| :=
  path_displacement hR.le hD hS (by rwa [sub_zero]) (f' := fun r => v r (X r)) hX
    (fun r hr => hv r hr (X r)) ht hs

private theorem trajectory_change {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖X t - X 0‖ ≤ (R + ‖X 0‖) / 64 := by
  have h := trajectory_displacement hR hD hS hsmall hv hX ht (left_mem_Icc.mpr hS)
  rw [sub_zero, abs_of_nonneg ht.1] at h
  have hp := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht.2 hD).trans hsmall)
    (add_nonneg hR.le (norm_nonneg (X 0)))
  linarith only [h, hp]

theorem trajectory_inner {t : ℝ} (ht : t ∈ Icc 0 S) (hx : ‖X 0‖ ≤ R / 8) :
    ‖X t‖ ≤ R / 2 := by
  have h := trajectory_change hR hD hS hsmall hv hX ht
  linarith only [hx, hR, h, norm_sub_norm_le (X t) (X 0)]

theorem trajectory_outer {t : ℝ} (ht : t ∈ Icc 0 S) (hx : 2 * R ≤ ‖X 0‖) :
    R ≤ ‖X t‖ := by
  have h := trajectory_change hR hD hS hsmall hv hX ht
  rw [norm_sub_rev] at h
  linarith only [hx, hR, h, norm_sub_norm_le (X 0) (X t)]

/-- Only the first trajectory must start outside the larger disk. When the
second one starts in the inner disk, the initial separation already dominates
the sum of the two displacements. -/
theorem trajectory_inverse (hY : Transport.Trajectory S v Y)
    (hLip : ∀ t ∈ Icc 0 S, ∀ x y, R ≤ ‖x‖ → R ≤ ‖y‖ →
      ‖v t x - v t y‖ ≤ D * ‖x - y‖)
    (hx : 5 * R / 2 ≤ ‖X 0‖) :
    ‖X 0 - Y 0‖ ≤ 2 * ‖X S - Y S‖ := by
  rcases le_total (2 * R) ‖Y 0‖ with hy | hy
  · refine short_inverse_along hD hX hY (left_mem_Icc.mpr hS) (right_mem_Icc.mpr hS)
      hS (by rwa [sub_zero]) (fun r hr => ?_)
    exact hLip r hr _ _
      (trajectory_outer hR hD hS hsmall hv hX hr (by linarith only [hx, hR]))
      (trajectory_outer hR hD hS hsmall hv hY hr hy)
  · have h₁ := trajectory_change hR hD hS hsmall hv hX (right_mem_Icc.mpr hS)
    have h₂ := trajectory_change hR hD hS hsmall hv hY (right_mem_Icc.mpr hS)
    have hd := norm_sub_norm_le (X 0 - Y 0) (X S - Y S)
    rw [norm_sub_rev (X 0 - Y 0), sub_sub_sub_comm] at hd
    have h := hd.trans (norm_sub_le (X S - X 0) (Y S - Y 0))
    linarith only [h₁, h₂, h, hx, hy, hR, norm_sub_norm_le (X 0) (Y 0)]

end Gsqg.Plane.Exterior
