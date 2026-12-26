module

public import Gsqg.Plane.Core.Packets
public import Gsqg.Plane.Core.Terminal.Transport

/-!
# Terminal observation of the normalized finite sums

All finite prefixes at one trial are transported by the same inverse
flow. Their gradients remain bounded in the polynomial weight of the
velocity estimate. Passing the derivative to the scalar bounds the
observed matrices, including at the center of a plateau.
-/

@[expose] public section
noncomputable section

open Set Function Metric
open scoped ContDiff

namespace Gsqg.Plane.Core

variable {a : StripSpace.Parameters} {R σ C η T : ℝ} {q : Field}
  {v Φ Ψ V : Velocity}

/-- The fixed first wave in units of the common spatial dilation. -/
theorem Seed.scaled_regular (hq : Seed R q) (α : ℝ) (hσ : 0 < σ) :
    ContDiff ℝ ∞ (scaledSeed α σ q) ∧ HasCompactSupport (scaledSeed α σ q) := by
  have hc : HasCompactSupport q := HasCompactSupport.intro
    (isCompact_closedBall 0 R) fun z hz =>
      hq.support z (le_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h)))
  refine ⟨contDiff_const.mul (hq.smooth.comp (contDiff_id.const_smul σ)),?_⟩
  exact (hc.comp_smul hσ.ne').mul_left (f := fun _ => σ ^ (-α))

/-- Smoothness, a common compact support and a first derivative bound,
simultaneously for all trials and all finite normalized prefixes. -/
theorem Box.prefix_regular (h : Box a) (hq : Seed R q) (hσ : 0 < σ) :
    (∀ (x : a.enlarge.space) j, ContDiff ℝ ∞ (prefixField a q σ x j)) ∧
    (∃ S : Set Point, IsCompact S ∧
      ∀ (x : a.enlarge.space) j, support (prefixField a q σ x j) ⊆ S) ∧
    (∃ B : ℝ, ∀ (x : a.enlarge.space) j z, ‖fderiv ℝ (prefixField a q σ x j) z‖ ≤ B) := by
  obtain ⟨hs,hc⟩ := hq.scaled_regular a.α hσ
  obtain ⟨D,hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  obtain ⟨A,_,hA⟩ := h.block_bound
  refine ⟨fun x j => hs.add (h.block_smooth x j),
    ⟨_,hc.isCompact.union (isCompact_closedBall (0 : Point) (Real.pi / 2)),
      fun x j z hz => ?_⟩,D+A,fun x j z => ?_⟩
  · by_cases e : scaledSeed a.α σ q z = 0
    · right
      refine mem_closedBall_zero_iff.mpr (h.block_support x j z fun ez => hz ?_)
      rw [prefixField,e,ez,add_zero]
    · exact Or.inl (subset_closure e)
  · change ‖fderiv ℝ (scaledSeed a.α σ q + block a x j) z‖ ≤ _
    rw [fderiv_add (hs.differentiable (by simp) z)
      ((h.block_smooth x j).differentiable (by simp) z)]
    exact (norm_add_le _ _).trans (add_le_add (hD _) (hA _ _ _))

private theorem smooth_final (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ v.uncurry (Local.Slab T)) :
    ContDiff ℝ ∞ (v T) :=
  hv.comp_contDiff (f := fun z => (T,z)) (contDiff_const.prodMk contDiff_id)
    (fun _ => ⟨right_mem_Icc.mpr hT.le,trivial⟩)

/-- The upper bound may depend on the particular trial and on its actual
terminal flow. It holds at every level without a matching condition. -/
theorem Box.terminal (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (x : a.enlarge.space) (hflow : Flow T v Φ Ψ) (hV : Background C η T V) :
    ∃ B : ℝ, ∀ n, ‖observe a.α (prefixField a q σ x n) Ψ V T‖ ≤ B := by
  obtain ⟨hu,⟨S,hS,hs⟩,A,hA⟩ := h.prefix_regular hq hσ
  have hT := hflow.positive
  exact Terminal.observe_bound h.αpos h.αlt hS (hs x) (hu x) (hA x)
    (smooth_final hT hflow.forward).continuous (smooth_final hT hflow.backward)
    (hflow.right T (right_mem_Icc.mpr hT.le))
    ((smooth_final hT hV.smooth).differentiable (by simp) 0)

end Gsqg.Plane.Core
