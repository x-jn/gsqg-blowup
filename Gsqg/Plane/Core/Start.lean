module

public import Gsqg.Plane.Core.Seed
public import Gsqg.Plane.Core.Tail
public import Gsqg.Plane.Core.Zoom.Trial

/-!
# Splitting the actual velocity and starting the first wave

The later packets contribute a uniformly small velocity in the original
coordinates even when the transport has large derivatives.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped ContDiff

namespace Gsqg.Plane.Core

variable {a : StripSpace.Parameters} {q : Field} {R σ α C η T t : ℝ} {v Φ Ψ : Velocity}

def normalizedTrial (a : StripSpace.Parameters) (q : Field) (σ : ℝ) (x : a.enlarge.space) : Field :=
  scaledSeed a.α σ q + rest a x 0

theorem Flow.input (h : Flow T v Φ Ψ) (ht : t ∈ Icc 0 T)
    {g : Field} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Local.BddInput (g ∘ Ψ t) := by
  obtain ⟨hu,hd⟩ := h.transported ht hs hc
  exact (Local.reg_compact 1 hu hd [] 0).base.input (left_mem_Icc.mpr zero_le_one)

theorem Box.law_prefix (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (F : Family a.α C η T (normalizedTrial a q σ)) (x : a.enlarge.space)
    (n : ℕ) (ht : t ∈ Icc 0 T) :
    F.v x t = Local.K a.α (prefixField a q σ x n ∘ F.Ψ x t) + F.V x t +
      Local.K a.α (rest a x n ∘ F.Ψ x t) := by
  obtain ⟨hs,⟨S,hS,hc⟩,_⟩ := h.prefix_regular hq hσ
  have hi := (F.flow x).input ht (hs x n)
    (HasCompactSupport.of_support_subset_isCompact hS (hc x n))
  have hj := (F.flow x).input ht (h.rest_smooth x n) (h.compact_rest x n)
  rw [F.law x t ht,normalizedTrial,h.prefixField_rest q σ x n]
  change Local.K a.α ((prefixField a q σ x n ∘ F.Ψ x t) +
    (rest a x n ∘ F.Ψ x t)) + F.V x t = _
  rw [Local.K_add h.αpos h.αlt hi hj,add_right_comm]

/-- The speed bound holds in the original physical equation. -/
theorem Box.perturbation (h : Box a) (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1)
    (F : Family a.α C η T (trial a q σ)) (x : a.enlarge.space) :
    ∃ w : Velocity, (∀ t ∈ Icc 0 T, ∀ z, ‖w t z‖ ≤ σ * tailCost a.α) ∧
      ∀ t ∈ Icc 0 T, F.v x t = Local.K a.α (q ∘ F.Ψ x t) + F.V x t + w t := by
  let G : Family a.α C η T (normalizedTrial a q σ) := F.zoomTrial hσ hu
  let w : Velocity := fun t z => σ • Local.K a.α (rest a x 0 ∘ G.Ψ x t) (σ⁻¹ • z)
  refine ⟨w,fun t ht z => ?_,fun t ht => ?_⟩
  · simp only [w,norm_smul_of_nonneg hσ.le]
    exact mul_le_mul_of_nonneg_left (h.velocity_rest x 0 (G.flow x) ht _) hσ.le
  funext z
  have e := congrFun (h.law_prefix hq hσ G x 0 ht) (σ⁻¹ • z)
  rw [prefixField_zero] at e
  change zoom σ (F.v x) t (σ⁻¹ • z) =
    (Local.K a.α (scaledSeed a.α σ q ∘ zoom σ (F.Ψ x) t) + zoom σ (F.V x) t +
      Local.K a.α (rest a x 0 ∘ G.Ψ x t)) (σ⁻¹ • z) at e
  rw [scaledSeed_comp_zoom _ hσ, Pi.add_apply, Pi.add_apply, K_scaledSeed _ hσ,
    zoom,zoom,smul_inv_smul₀ hσ.ne'] at e
  simpa only [smul_inv_smul₀ hσ.ne',smul_add,Pi.add_apply,w] using
    congrArg (fun y => σ • y) e

theorem exists_scale (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ * tailCost α ≤ ε := by
  let d := max 1 (tailCost α)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  let s := min 1 (ε / d)
  have hs : 0 < s := lt_min zero_lt_one (div_pos hε hd)
  exact ⟨s,hs,min_le_left _ _,(mul_le_mul_of_nonneg_left (le_max_right 1 _) hs.le).trans
    ((le_div_iff₀ hd).mp (min_le_right _ _))⟩

end Gsqg.Plane.Core
