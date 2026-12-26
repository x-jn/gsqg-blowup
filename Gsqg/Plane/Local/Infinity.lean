module

public import Gsqg.Plane.Local.Infinity.Barrier

/-!
# No escape of the first gradient singularity to infinity

A finite lifespan for any planar Schwartz datum forces a nonempty
compact set of singular points. At one fixed point the local critical
gradient integral diverges in every open neighborhood, simultaneously
for all powers at least the active scalar exponent.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace Gsqg.Plane.Local

variable {α T : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- The gradient tends to zero at spatial infinity uniformly over the
whole finite time interval, even at the maximal lifespan. -/
theorem gradient_tail (ha : 0 < α) (hb : α < 1) (h : RegularBefore α f T θ u)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : t ∈ Ico 0 T) (x : E)
    (hx : Infinity.radius α T ε⁻¹ f ≤ ‖x‖) :
    ‖fderiv ℝ (θ t) x‖ < ε := by
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  have hm := Infinity.tail ha hb (h S (ht.1.trans_lt htS) hST)
    (show t ∈ Icc 0 S from ⟨ht.1,htS.le⟩) ht.2.le (inv_pos.mpr hε) hx
  rwa [inv_mul_lt_iff₀ hε,mul_one] at hm

theorem compact_singularSet (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T) :
    IsCompact (singularSet T θ) ∧ singularSet T θ ⊆ closedBall 0 (Infinity.radius α T 1 f) ∧
      ∃ x ∈ singularSet T θ, ∀ U : Set E, IsOpen U → x ∈ U → ∀ q : ℝ, α ≤ q →
        (∫⁻ t in Ico 0 T, eLpNorm (fun y => ‖fderiv ℝ (θ t) y‖) ⊤ (volume.restrict U) ^ q) = ⊤ := by
  let K := closedBall (0 : E) (Infinity.radius α T 1 f)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hB (t) (ht : t ∈ Ico 0 T) (x : E) (hx : x ∉ K) : ‖fderiv ℝ (θ t) x‖ ≤ 1 := by
    have hrad : Infinity.radius α T 1 f ≤ ‖x‖ := by
      unfold K at hx
      rw [mem_closedBall,dist_zero_right,not_le] at hx
      exact hx.le
    exact (gradient_tail ha hb (regular_before h hT he) one_pos t ht x (by simpa using hrad)).le
  obtain ⟨x,_,hx,hu⟩ := exists_singular_eLpNorm_point ha hb hT h he hB hK
  exact ⟨isCompact_singularSet hB hK,
    (by simpa only [hK.isClosed.closure_eq] using singularSet_subset_closure hB),x,hx,hu⟩

end Gsqg.Plane.Local
