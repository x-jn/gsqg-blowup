module

public import Gsqg.Plane.Seed.KernelAbsolute

/-!
# Uniform seed estimates for the physical planar velocity

A single constant works for all layer widths and all finite observation
tolerances. In the gradient estimate the cutoff is selected before the
width, the scalar profiles and the weighted discrepancy.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace Gsqg.Plane.Seed

open SlabKernel

variable {α : ℝ}

theorem kernel_control (ha : 0 < α) (hu : α < 1) : ∃ C, KernelControl α C := by
  obtain ⟨C,h⟩ := bounds α
  let D := max (C * mass α) (max (2 * loss α C * mass α) (9*C*mass α))
  have h₁ : C * mass α ≤ D := le_max_left _ _
  have h₂ : 2 * loss α C * mass α ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 9*C*mass α ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,(mul_pos h.pos (mass_pos ha hu)).trans_le h₁,?_,?_,?_,?_⟩
  · intro B q hB hq x
    rw [SlabKernel.velocity_eq]
    exact (h.integral ha hu hB hq le_rfl x).2.trans
      (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hB))
  · intro B δ q W hB hδ hq hW he x
    rw [SlabKernel.velocity_eq,SlabKernel.velocity_eq]
    refine (h.weighted ha hu hB hδ hq hW he x).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hB)) hδ) (by positivity)
  · intro ε he
    filter_upwards [h.truncate ha hu ε he] with d hd W hW x
    rw [SlabKernel.velocity_eq]
    exact hd hW x
  · intro ε he
    filter_upwards [h.moment_limit ha hu ε he] with d hd B δ q W hB hδ hq hW heq _hc hp hw
    rw [(SlabKernel.has_derivative ha hu hB hq hp).fderiv]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ z, moment α 0 W z) _).trans
      (add_le_add ?_ (hd hW hw))
    exact (h.moment_difference ha hu hB hδ hq hW heq hp (small_plateau hw)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hB)) hδ)

/-- In moving coordinates the velocity comparison survives loss of
central symmetry. The subtraction at the origin is performed on both
physical velocities. In particular the estimate applies when one
profile is compact and the other is periodic in the first coordinate. -/
theorem SlabKernel.anchored_difference (ha : 0 < α) (hu : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B M δ : ℝ} {q W : Field}, 0 < B → 0 ≤ M → 0 ≤ δ →
    Measurable q → Measurable W → (∀ z, |q z| ≤ M) → (∀ z, |W z| ≤ M) →
    (∀ z : Point, B ≤ |z.2| → q z = 0) → (∀ z : Point, B ≤ |z.2| → W z = 0) →
    Close δ q W → ∀ x,
    ‖(Local.K α q x - Local.K α q 0) - (Local.K α W x - Local.K α W 0)‖ ≤
      D * B ^ (1-α) * δ * (1+‖x‖) := by
  obtain ⟨D,hD,hv⟩ := weighted_layer ha hu
  obtain ⟨C,h⟩ := bounds α
  refine ⟨D,hD,?_⟩
  intro B M δ q W hB hM hδ hq hW hqb hWb hqs hWs he x
  let e : Field := fun z => q z-W z
  have hs (z : Point) (hz : B ≤ |z.2|) : e z = 0 := by
    rw [show e z = q z-W z from rfl,hqs z hz,hWs z hz,sub_zero]
  have hb (z : Point) : |e z| ≤ M+M :=
    (abs_sub _ _).trans (add_le_add (hqb z) (hWb z))
  have hi (y : Point) : Local.K α e y = Local.K α q y - Local.K α W y := by
    simp_rw [velocity_eq,Kernel.convolve_eq,show e = (fun z => q z-W z) from rfl,sub_smul]
    exact integral_sub (h.absolute ha hu hB hM hq hqs hqb le_rfl y).1
      (h.absolute ha hu hB hM hW hWs hWb le_rfl y).1
  have hu' := (hv (e := e) hB (add_nonneg hM hM) hδ (hq.sub hW) hs hb he x).2
  rw [hi,hi] at hu'
  rw [show (Local.K α q x - Local.K α q 0) - (Local.K α W x - Local.K α W 0) =
    (Local.K α q x - Local.K α W x) - (Local.K α q 0 - Local.K α W 0) by abel]
  exact hu'

end Gsqg.Plane.Seed
