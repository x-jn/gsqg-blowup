module

public import Gsqg.Plane.Local.NormalizeFlow
public import Gsqg.Plane.Exterior.Locality

/-!
# Returning the separation estimates to physical coordinates

The radius and the thickness of the gap shrink with the length factor.
The gradient bound grows by the amplitude divided by that length.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {α S N ρ r δ B t : ℝ} {F G f : Data} {x₀ : E}
    {θ : ScalarPath} {u : VectorPath}

private theorem scaled_lip {A : ℝ} {g : E → ℝ}
    (hA : 0 ≤ A) (hρ : 0 < ρ) (hg : Differentiable ℝ g)
    (hB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) (x : E) :
    ‖fderiv ℝ (fun y => A * g (ρ⁻¹ • (y - x₀))) x‖ ≤ A * B * ρ⁻¹ := by
  have h₀ := (norm_nonneg _).trans (hB 0)
  refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun y => ?_)
  have h : ‖g (ρ⁻¹ • (y-x₀)) - g (ρ⁻¹ • (x-x₀))‖ ≤
      B * ‖ρ⁻¹ • (y-x₀) - ρ⁻¹ • (x-x₀)‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg z) (fun z _ => hB z) convex_univ (mem_univ _) (mem_univ _)
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hρ).le] at h
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg hA]
  exact (mul_le_mul_of_nonneg_left h hA).trans_eq (by ring)

private theorem scaled_distance (hN : 0 < N) (hρ : 0 < ρ)
    (p : SmoothField S (pullVelocity u))
    (q : SmoothField (S*N) (pullVelocity (normalizedVelocity N ρ x₀ u)))
    (ht : t ∈ Icc 0 S) (x : E) :
    ‖x - p.forwardE t x₀‖ =
      ρ * ‖ρ⁻¹ • (x - x₀) - q.forwardE (N*t) 0‖ := by
  have hf := normalized_forward hN hρ p q ht 0
  rw [smul_zero,zero_add] at hf
  calc
    _ = ‖ρ • (ρ⁻¹ • (x - x₀) - q.forwardE (N*t) 0)‖ := by
      rw [hf,smul_sub,smul_inv_smul₀ hρ.ne']
      congr 1
      abel
    _ = _ := by rw [norm_smul,Real.norm_of_nonneg hρ.le]

theorem restore_separated (hN : 0 < N) (hρ : 0 < ρ)
    (q : SmoothField (S*N) (pullVelocity (normalizedVelocity N ρ x₀ u)))
    (hs : Separated (S*N) F G r δ B 0 (normalizedVelocity N ρ x₀ u)) :
    Separated S (restoreAt α N hρ x₀ F) (restoreAt α N hρ x₀ G)
      (ρ*r) (ρ*δ) (N * ρ^α * B * ρ⁻¹) x₀ u := by
  intro p t ht x
  have hN' := normalized_time hN ht
  have he := hs q (N*t) hN' (ρ⁻¹ • (x-x₀))
  refine ⟨?_,?_,?_⟩
  · intro hx
    rw [scaled_distance hN hρ p q ht] at hx
    rw [restoreAt_apply,normalized_backward hN hρ p q ht,
      he.1 ((mul_lt_mul_iff_right₀ hρ).mp hx),mul_zero]
  · intro hx
    rw [scaled_distance hN hρ p q ht,← mul_add] at hx
    rw [restoreAt_apply,restoreAt_apply,normalized_backward hN hρ p q ht,
      he.2.1 ((mul_lt_mul_iff_right₀ hρ).mp hx),sub_self,smul_zero]
  · let g := fun y => G (q.backwardE (N*t) y)
    have hg : ContDiff ℝ ∞ g := (G.smooth ⊤).comp
      (q.backwardE_smooth.comp_contDiff
        ((contDiff_const (c := N*t)).prodMk contDiff_id) (fun _ => ⟨hN',trivial⟩))
    have hB : ∀ y, ‖fderiv ℝ g y‖ ≤ B := fun y => (hs q (N*t) hN' y).2.2
    have hi : (fun y => restoreAt α N hρ x₀ G (p.backwardE t y)) =
        (fun y => N * ρ ^ α * g (ρ⁻¹ • (y - x₀))) := by
      funext y
      rw [restoreAt_apply,normalized_backward hN hρ p q ht]
    rw [hi]
    exact scaled_lip (by positivity) hρ (hg.differentiable (by simp)) hB x

/-- The spatial gap from the normalized separation lemma, with a translated
physical center and the time accelerated by `N`. -/
theorem separated_of_inputs {R ε m l n k T D : ℝ} {g j : Data}
    (a : Exterior.Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hb : α < 1) (w : Exterior.Window α R ε D T)
    (hN : 0 < N) (hρ : 0 < ρ) (hS : S * N ≤ T)
    (h : Solves α (restoreAt α N hρ x₀ (f+g+j)) S θ u) :
    Separated S (restoreAt α N hρ x₀ f) (restoreAt α N hρ x₀ (g+j))
      (ρ*(R/2)) (ρ*(R/2)) (N * ρ^α * (4*l+4*k) * ρ⁻¹) x₀ u := by
  obtain ⟨ψ,hψ⟩ := normalized_solves hN hρ h
  exact restore_separated hN hρ (physical ha hb hψ) (a.separated ha hb w hS hψ)

end Gsqg.Plane.Local
