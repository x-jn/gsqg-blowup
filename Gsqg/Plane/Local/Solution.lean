module

public import Gsqg.Plane.Local.Iteration
public import Gsqg.Plane.Local.Comparison
public import Gsqg.Plane.Local.Lifetime

/-!
# Closed and maximal smooth solutions on the plane

The common time depends on four low-order Schwartz seminorms only.
The bound on the convolution is proved for all exponents strictly
between zero and one. No spatial symmetry or cancellation of the mean
is imposed on the datum.
-/

@[expose] public section
noncomputable section
open Set
open scoped ENNReal
namespace Gsqg.Plane.Local

variable {α C S M : ℝ}

/-- The time in the weighted Picard estimate is admissible for the
nonlinear equation with its Euclidean convolution law. -/
theorem exists_through (ha : 0 < α) (hb : α < 1) (hC : 0 ≤ C)
    (ho : OperatorBound α C) (hM : 0 ≤ M) (hS : 0 < S)
    (hs : S ≤ duration C M) {f : Data} (hg : AtMost 2 1 (pull f) M) :
    ExistsThrough α f S := by
  obtain ⟨w,hr,h0,h⟩ := exists_iteration ha hb hC ho hS f
  obtain ⟨A,h₀,hA⟩ := convergent_iteration ha hb hC ho hM hs hg hr h0 h
  exact solution_limit ha hb hr (fun i => (h i).toPassive) h₀ hA

/-- A common positive closed time for all data in a sublevel set of `low`. -/
theorem common_interval (ha : 0 < α) (hb : α < 1) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ ∀ f : Data, low f ≤ M → ExistsThrough α f S := by
  obtain ⟨C,hC,ho⟩ := K_bound ha hb
  have hc := zero_le_one.trans hC
  have hM : 0 ≤ max 0 (2*M) := le_max_left ..
  have hp := duration_pos hc hM
  refine ⟨_, hp, fun f hf => exists_through ha hb hc ho hM hp le_rfl ?_⟩
  intro p hlen x
  exact (pull_low f p hlen x).trans ((mul_le_mul_of_nonneg_left hf zero_le_two).trans
    (le_max_right ..))

/-- Every Schwartz datum has a unique maximal path on all shorter
closed time intervals. The supremum may be infinite. -/
theorem exists_maximal (ha : 0 < α) (hb : α < 1) (f : Data) :
    ∃ θ u, Maximal α f θ u :=
  maximal_of_common (fun h h' => unique_closed ha hb h h') (common_interval ha hb) f

theorem lifetime_pos (ha : 0 < α) (hb : α < 1) (f : Data) : 0 < lifetime α f := by
  obtain ⟨θ,u,h⟩ := exists_maximal ha hb f
  exact h.positive

theorem existsThrough_iff (ha : 0 < α) (hb : α < 1) (f : Data) (hS : 0 < S) :
    ExistsThrough α f S ↔ ENNReal.ofReal S < lifetime α f := by
  obtain ⟨θ,u,h⟩ := exists_maximal ha hb f
  exact ⟨h.extendible _,fun hl => ⟨θ,u,h.solves _ hS hl⟩⟩

theorem short_iff (ha : 0 < α) (hb : α < 1) (f : Data) (τ : ℝ) :
    Short α τ f ↔ lifetime α f < ENNReal.ofReal τ :=
  ⟨fun h => h.1, fun h => ⟨h, exists_maximal ha hb f⟩⟩

end Gsqg.Plane.Local
