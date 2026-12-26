module

public import Gsqg.Plane.Core.General.Packets
public import Gsqg.Plane.Core.Terminal.Normalization
public import Gsqg.Plane.Seed.MotionTransport

/-!
# Uniform terminal bound in a material frame

All finite prefixes of a fixed trial travel under the same motion.
Neither the initial derivative bound nor its transport uses reflection
symmetry. The final constant can depend on the trial.
-/

@[expose] public section
noncomputable section

open Set Function Metric
open scoped ContDiff

namespace Gsqg.Plane.Core.Plan.Ready

open General (Space)

variable {p : Plan} {a : StripSpace.Parameters} {q : Field} {R σ C η T t : ℝ}
  {v Φ Ψ V : Velocity} (hr : p.Ready a) (hq : Seed R q) (hσ : 0 < σ)
include hr hq hσ

/-- Smoothness, a common compact support and a uniform first derivative
bound for all finite prefixes of every trial. -/
theorem prefix_regular :
    (∀ (x : Space p a) j, ContDiff ℝ ∞ (General.prefixField q σ x j)) ∧
    (∃ S : Set Point, IsCompact S ∧
      ∀ (x : Space p a) j, support (General.prefixField q σ x j) ⊆ S) ∧
    (∃ B : ℝ, ∀ (x : Space p a) j z, ‖fderiv ℝ (General.prefixField q σ x j) z‖ ≤ B) := by
  obtain ⟨hs,hc⟩ := hq.scaled_regular a.α hσ
  obtain ⟨D,hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  obtain ⟨A,_,hA⟩ := hr.block_bound
  refine ⟨fun x j => hs.add (hr.block_smooth x j),
    ⟨_,hc.isCompact.union (isCompact_closedBall (0 : Point) (Real.pi / 2)),
      fun x j z hz => ?_⟩,D+A,fun x j z => ?_⟩
  · by_cases e : scaledSeed a.α σ q z = 0
    · right
      refine mem_closedBall_zero_iff.mpr (hr.block_support x j z fun ez => hz ?_)
      rw [General.prefixField,e,ez,add_zero]
    · exact Or.inl (subset_closure e)
  · change ‖fderiv ℝ (scaledSeed a.α σ q + General.block x j) z‖ ≤ _
    rw [fderiv_add (hs.differentiable (by simp) z)
      ((hr.block_smooth x j).differentiable (by simp) z)]
    exact (norm_add_le _ _).trans (add_le_add (hD _) (hA _ _ _))

theorem prefix_transported (x : Space p a) (n : ℕ) (hf : Motion T v Φ Ψ)
    (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (General.prefixField q σ x n ∘ Ψ t) ∧
      HasCompactSupport (General.prefixField q σ x n ∘ Ψ t) := by
  obtain ⟨hu,⟨S,hS,hs⟩,_⟩ := hr.prefix_regular hq hσ
  exact hf.transported ht (hu x n)
    (HasCompactSupport.of_support_subset_isCompact hS (hs x n))

/-- A fixed motion gives a bound simultaneous in the number of waves
at each specified time, with no matching or recovery condition. -/
theorem observe_bound_at (x : Space p a) (hf : Motion T v Φ Ψ)
    (hV : General.Background C η T V) (ht : t ∈ Icc 0 T) :
    ∃ B : ℝ, ∀ n, ‖observe a.α (General.prefixField q σ x n) Ψ V t‖ ≤ B := by
  obtain ⟨hu,⟨S,hS,hs⟩,A,hA⟩ := hr.prefix_regular hq hσ
  exact Terminal.observe_bound hr.box.αpos hr.box.αlt hS (hs x) (hu x) (hA x)
    (Terminal.slice_smooth hf.forward ht).continuous (Terminal.slice_smooth hf.backward ht)
    (hf.right t ht) ((Terminal.slice_smooth hV.smooth ht).differentiable (by simp) 0)

/-- The upper bound used against the increasing terminal stretches. -/
theorem terminal (x : Space p a) (hf : Motion T v Φ Ψ) (hV : General.Background C η T V) :
    ∃ B : ℝ, ∀ n, ‖observe a.α (General.prefixField q σ x n) Ψ V T‖ ≤ B :=
  hr.observe_bound_at hq hσ x hf hV (right_mem_Icc.mpr hf.positive.le)

end Gsqg.Plane.Core.Plan.Ready
