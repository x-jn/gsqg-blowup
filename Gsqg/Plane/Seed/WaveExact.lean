module

public import Gsqg.Plane.Seed.Wave
public import Gsqg.Plane.Seed.WaveMatrix
public import Gsqg.Plane.Seed.KernelAbsolute

/-!
# S4 for the actual full-plane velocity gradient

The cutoff used when comparing with a compact trial can also be
removed in the reference matrix itself.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Seed

open SlabKernel (J moment)
open LevelVelocity (Kd)
open GevreyBump (ρ)
open FirstStretch (full freq waveAt)
open MovingFrame (Mat traceless)
open Stretch (entries)

variable {α C c A L f : ℝ} {W : Path}

/-- Reflection of the displacement in the absolutely convergent
convolution gives the odd velocity of an even layer. -/
theorem Layer.odd_velocity {B : ℝ} {q : Field} (h : Layer B q)
    (α : ℝ) (z : Point) : Local.K α q (-z) = -Local.K α q z := by
  rw [SlabKernel.velocity_eq]
  unfold Kernel.convolve
  have he := integral_neg_eq_self (fun y => q (-z-y) • J α 0 y) volume
  refine he.symm.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [show -z - -y = -(z-y) by abel,h.even,SlabKernel.odd,smul_neg]

/-- Horizontal periodicity is preserved without any vertical
periodization of the kernel. -/
theorem periodic_velocity {q : Field} {P : ℝ}
    (h : ∀ X Y, q (X+P,Y) = q (X,Y)) (α X Y : ℝ) :
    Local.K α q (X+P,Y) = Local.K α q (X,Y) := by
  rw [SlabKernel.velocity_eq]
  unfold Kernel.convolve
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : (X+P,Y) - y = (X-y.1+P,Y-y.2) := by
    ext <;> simp [add_sub_right_comm]
  dsimp only
  rw [he,h,show (X,Y) - y = (X-y.1,Y-y.2) from rfl]

/-- The physical central Jacobian is the limit of the finite-cutoff
Jacobians for the same scalar, uniformly in time on the reference slab. -/
theorem Motion.uniform_matrix (h : Motion α A L W) (ha : 0 < α) (hu : α < 1)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, ∀ t ∈ full L,
      ‖fderiv ℝ (Local.K α (W t)) 0 - fderiv ℝ (Kd ρ α d (W t)) 0‖ ≤ ε := by
  obtain ⟨K,hK⟩ := SlabKernel.bounds α
  filter_upwards [hK.moment_limit ha hu ε he] with d hd t ht
  rw [SlabKernel.derivative ha hu (h.layer t ht) (h.plateau t ht)]
  exact hd (h.layer t ht) (h.plateau t ht)

/-- The actual Jacobian has the same constants as every sufficiently
large finite cutoff, including the sharp time derivative bound at the
endpoints. -/
theorem WaveControl.result (h : WaveControl α c A L f W) (ha : 0 < α) (hu : α < 1)
    (hker : KernelControl α C) (hA : 0 ≤ A) (hL : 0 < L) :
    FirstMatrix.Result c A L f (fun t => fderiv ℝ (Local.K α (W t)) 0) := by
  let M : ℝ → ℝ → Mat := fun d t => fderiv ℝ (Kd ρ α d (W t)) 0
  let N : ℝ → Mat := fun t => fderiv ℝ (Local.K α (W t)) 0
  have hi := FirstMatrix.unique hL
  have hlim (t) (ht : t ∈ full L) : Tendsto (fun d => M d t) atTop (𝓝 (N t)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h.uniform_matrix ha hu (ε/2) (half_pos he)] with d hd
    rw [dist_eq_norm,norm_sub_rev]
    exact (hd t ht).trans_lt (half_lt_self he)
  have hvalues (t) (ht : t ∈ full L) : traceless (N t) ∧
      FirstScale.entryBounds c A (waveAt L f t) 0
        (entries (N t)).b (entries (N t)).a (entries (N t)).c :=
    WaveFlow.closed_values (hlim t ht)
      (h.matrix.mono fun _ hd => ⟨hd.trace t ht, hd.bounds t ht⟩)
  obtain ⟨K,hK⟩ := SlabKernel.bounds α
  have hdiff : DifferentiableOn ℝ N (full L) := by
    refine WaveFlow.differentiable_matrix ha hker hK h.toMotion hA hi ?_ ?_
    · exact fun t ht => hK.integrable_moment ha (h.layer t ht)
        (SlabKernel.small_plateau (h.plateau t ht)) le_rfl
    · exact fun t ht => SlabKernel.derivative ha hu (h.layer t ht) (h.plateau t ht)
  have hs : FirstMatrix.SmoothTime L A N := by
    intro t ht
    have hd := (hdiff t ht).hasDerivWithinAt
    refine ⟨_,hd,WaveFlow.slope_bound (hi t ht) hd ?_⟩
    intro u hu
    apply le_of_tendsto ((hlim u hu).sub (hlim t ht)).norm
    filter_upwards [h.matrix] with d hM
    choose! D hD hB using hM.derivative
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hD hB ht hu
  exact ⟨fun t ht => (hvalues t ht).1, fun t ht => (hvalues t ht).2,
    hs, hs.regular hA⟩

/-- An infinite horizontal reference wave with both the stability
interface and S4 for its exact velocity gradient. -/
theorem wave_exact (ha : 0 < α) (hu : α < 1) (hker : KernelControl α C)
    (hgraph : ∀ {ε : ℝ}, 0 < ε → ReferenceGraph α ha hu ε) :
    ∃ c A lo hi : ℝ, 0 < c ∧ c ≤ A ∧ 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ L : ℝ in atTop,
      ∃ f ∈ Icc lo hi, ∃ W : Path, WaveControl α c A L f W ∧
        FirstMatrix.Result c A L f (fun t => fderiv ℝ (Local.K α (W t)) 0) := by
  obtain ⟨c,A,lo,hi,hc,hA,hlo,hhi,hw⟩ := wave ha hu hker hgraph
  refine ⟨c,A,lo,hi,hc,hA,hlo,hhi,?_⟩
  filter_upwards [hw,eventually_gt_atTop (0:ℝ)] with L h hL
  obtain ⟨f,hf,W,hW⟩ := h
  exact ⟨f,hf,W,hW,hW.result ha hu hker (hc.le.trans hA) hL⟩

end Gsqg.Plane.Seed
