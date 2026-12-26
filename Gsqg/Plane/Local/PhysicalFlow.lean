module

public import Gsqg.Plane.Local.Jacobian
public import Gsqg.Plane.Local.Divergence

/-!
# The canonical flow of a physical solution

Closed-slab boundedness follows from compactness of the scalar path in
Schwartz space and bounds on the first two differentiated convolutions.
-/

@[expose] public section
noncomputable section

open Set Module MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {α S t : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- A simultaneous pointwise estimate on the velocity and its derivative
using the low Schwartz seminorms. -/
theorem K_low_bound (ha : 0 < α) (hb : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Data) (x : Point),
      ‖K α (pull g) x‖ ≤ C * low g ∧ ‖fderiv ℝ (K α (pull g)) x‖ ≤ C * low g := by
  obtain ⟨C,hC,hbnd⟩ := K_bound ha hb
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine ⟨4 * C, by positivity, ?_⟩
  intro g x
  have hnn : 0 ≤ 2 * low g := (mul_nonneg (W_nonneg _ _) (abs_nonneg _)).trans
    (pull_low g [] (by decide) 0)
  have h0 : 0 ≤ C * (2 * low g) := mul_nonneg hc hnn
  constructor
  · have he := hbnd _ _ (smooth_pull g).continuous hnn (pull_low g [] (by decide)) x
    exact he.trans (by linarith)
  · have he : 4 * C * low g = 2 * (C * (2 * low g)) := by ring
    rw [he]
    apply two_columns h0
    intro i
    rw [K_pull_directional ha hb]
    exact hbnd _ _ (pull_directional_input g _).1 hnn (pull_low g [i] (by simp)) x

/-- Every physical solution has a global, smooth, bounded flow on its slab. -/
theorem physical (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u) :
    SmoothField S (pullVelocity u) := by
  obtain ⟨C,hC,hbound⟩ := K_low_bound ha hb
  have hc : Continuous low := by unfold low; fun_prop
  obtain ⟨B,hB⟩ :=
    (isCompact_Icc.image_of_continuousOn (hc.comp_continuousOn h.decay)).bddAbove
  refine ⟨h.positive,(ofSolves h).velocitySmooth,C*B,?_⟩
  intro t ht x
  have he : C * low (θ t) ≤ C * B := mul_le_mul_of_nonneg_left (hB ⟨t,ht,rfl⟩) hC
  rw [pullVelocity_eq h ht]
  exact ⟨(hbound _ x).1.trans he, (hbound _ x).2.trans he⟩

theorem physical_transport (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (x : Point) :
    pull (θ t) ((physical ha hb h).forward t x) = pull f x :=
  (physical ha hb h).forward_transport (ofSolves h) ht x

theorem physical_pullback (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) :
    pull (θ t) = pull f ∘ (physical ha hb h).backward t :=
  (physical ha hb h).pullback (ofSolves h) ht

end Gsqg.Plane.Local
