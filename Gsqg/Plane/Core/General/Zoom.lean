module

public import Gsqg.Plane.Core.General.Zoom.Trial
public import Gsqg.Plane.Core.General.Zoom.Speed
public import Gsqg.Plane.Core.General.Packets.Tail

/-!
# The true velocity of a moving trial

Both terms of the split use the same inverse motion. The subtracted
constant is also split, so the perturbation bound applies to the velocity
relative to the material point in the original physical coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Gsqg.Plane.Core.Plan.Ready

open General (Space)

variable {p : Plan} {a : StripSpace.Parameters} {q : Field} {R σ C η T t : ℝ}
    {v Φ Ψ : Velocity} (hr : p.Ready a)

include hr

theorem prefixField_rest (q : Field) (σ : ℝ) (x : Space p a) (n : ℕ) :
    scaledSeed a.α σ q + General.rest x 0 =
      General.prefixField q σ x n + General.rest x n := by
  funext z
  induction n with
  | zero => rw [General.prefixField_zero]
  | succ n ih =>
    rw [ih, Pi.add_apply, Pi.add_apply, hr.rest_split x n z]
    simp only [General.prefixField, General.block, Finset.sum_range_succ, add_assoc]

theorem velocity_rest (x : Space p a) (n : ℕ)
    (hf : Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (z : Point) :
    ‖relativeK a.α (General.rest x n ∘ Ψ t) z‖ ≤ General.tailCost a.α :=
  General.relative_speed hr.box.αpos hr.box.αlt (hr.rest_smooth x n) (hr.rest_compact x n)
    (hr.rest_unit x n) (hr.rest_support x n) hf ht z

/-- Absolute convergence at each point, prior to centering the velocity. -/
theorem normalized_relativeLaw (hq : Seed R q) (hσ : 0 < σ)
    (F : General.Family a.α C η T (General.normalizedTrial q σ : Space p a → Field))
    (x : Space p a) :
    RelativeLaw a.α T (General.normalizedTrial q σ x) (F.v x) (F.V x) (F.Ψ x) := by
  obtain ⟨hs,hk⟩ := hq.scaled_regular a.α hσ
  refine ⟨?_, F.law x⟩
  intro r ht z
  have hi := (F.flow x).component_input ht hs.continuous hk
  have hj := (F.flow x).component_input ht (hr.rest_smooth x 0).continuous (hr.rest_compact x 0)
  exact (hi.add hj).integrable hr.box.αpos hr.box.αlt z

/-- Restoring the original length unit gives absolute convergence in
the physical family as well. Both integrals in the relative velocity
are therefore genuine integrals. -/
theorem trial_relativeLaw (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1)
    (F : General.Family a.α C η T (General.trial q σ : Space p a → Field))
    (x : Space p a) :
    RelativeLaw a.α T (General.trial q σ x) (F.v x) (F.V x) (F.Ψ x) := by
  have h := hr.normalized_relativeLaw hq hσ (F.zoomTrial hσ hu) x
  refine ⟨?_, F.law x⟩
  intro r ht z
  have hi := h.integrable r ht (σ⁻¹ • z)
  change Integrable (fun y : E =>
    (General.normalizedTrial q σ x ∘ zoom σ (F.Ψ x) r)
      (σ⁻¹ • z - Local.L.symm y) • kernel a.α y) at hi
  rw [← General.scaledSeed_trial hσ q x, scaledSeed_comp_zoom _ hσ] at hi
  have hj := (scaledSeed_integrable_iff a.α hσ (General.trial q σ x ∘ F.Ψ x r)
    (σ⁻¹ • z)).mp hi
  rwa [smul_inv_smul₀ hσ.ne'] at hj

/-- Split the material velocity into an observed prefix, an external
field and the actual increment due to all remaining packets. -/
theorem law_prefix (hq : Seed R q) (hσ : 0 < σ)
    (F : General.Family a.α C η T (General.normalizedTrial q σ : Space p a → Field))
    (x : Space p a) (n : ℕ) (ht : t ∈ Icc 0 T) :
    F.v x t = relativeK a.α (General.prefixField q σ x n ∘ F.Ψ x t) + F.V x t +
      relativeK a.α (General.rest x n ∘ F.Ψ x t) := by
  obtain ⟨hs,hk⟩ := hq.scaled_regular a.α hσ
  have seed := (F.flow x).component_input ht hs.continuous hk
  have tail (j : ℕ) := (F.flow x).component_input ht
    (hr.rest_smooth x j).continuous (hr.rest_compact x j)
  have hi : Local.BddInput (General.prefixField q σ x n ∘ F.Ψ x t) := by
    have he := hr.prefixField_rest q σ x n
    rw [← sub_eq_of_eq_add he]
    exact (seed.add (tail 0)).sub (tail n)
  rw [F.law x t ht, General.normalizedTrial, hr.prefixField_rest q σ x n]
  change relativeK a.α ((General.prefixField q σ x n ∘ F.Ψ x t) +
    (General.rest x n ∘ F.Ψ x t)) + F.V x t = _
  rw [relativeK_add hr.box.αpos hr.box.αlt hi (tail n), add_right_comm]

/-- The first wave is perturbed by the full transported tail. The same
budget works at every trial, without any derivative bound on the flow. -/
theorem perturbation (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1)
    (F : General.Family a.α C η T (General.trial q σ : Space p a → Field))
    (x : Space p a) :
    ∃ w : Velocity, (∀ t ∈ Icc 0 T, ∀ z, ‖w t z‖ ≤ σ * General.tailCost a.α) ∧
      ∀ t ∈ Icc 0 T, F.v x t = relativeK a.α (q ∘ F.Ψ x t) + F.V x t + w t := by
  let G := F.zoomTrial hσ hu
  let w : Velocity := fun t z => σ • relativeK a.α (General.rest x 0 ∘ G.Ψ x t) (σ⁻¹ • z)
  refine ⟨w,fun t ht z => ?_,fun t ht => ?_⟩
  · simp only [w,norm_smul_of_nonneg hσ.le]
    exact mul_le_mul_of_nonneg_left (hr.velocity_rest x 0 (G.flow x) ht _) hσ.le
  funext z
  have e := congrFun (hr.law_prefix hq hσ G x 0 ht) (σ⁻¹ • z)
  rw [General.prefixField_zero] at e
  change zoom σ (F.v x) t (σ⁻¹ • z) =
    (relativeK a.α (scaledSeed a.α σ q ∘ zoom σ (F.Ψ x) t) + zoom σ (F.V x) t +
      relativeK a.α (General.rest x 0 ∘ G.Ψ x t)) (σ⁻¹ • z) at e
  rw [scaledSeed_comp_zoom _ hσ, Pi.add_apply, Pi.add_apply, relativeK_scaledSeed _ hσ,
    zoom, zoom, smul_inv_smul₀ hσ.ne'] at e
  simpa only [smul_inv_smul₀ hσ.ne',smul_add,Pi.add_apply,w] using
    congrArg (fun y => σ • y) e

end Gsqg.Plane.Core.Plan.Ready
