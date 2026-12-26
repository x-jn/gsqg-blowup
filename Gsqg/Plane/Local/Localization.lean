module

public import Gsqg.Plane.Local.OutsideLimit

/-!
# Localization for a separated planar solution

A bound on the absolute velocity and a strict spatial margin suffice.
The normalized core construction enters only in the application.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal

namespace Gsqg.Plane.Local

variable {α T V r δ B R : ℝ} {F G : Data} {x₀ : E} {θ : ScalarPath}
    {u : VectorPath} {Ω : Set E}

theorem localized_of_separated (ha : 0 < α) (hb : α < 1) (hr : 0 < r)
    (hd : 0 < δ) (hB : 0 ≤ B) (hT : 0 < T)
    (h : Maximal α (F+G) θ u) (he : lifetime α (F+G) = ENNReal.ofReal T)
    (hs : SeparatedBefore T F G r δ B x₀ u)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V)
    (hΩ : IsOpen Ω) (hR : r+V*T < R) (hsub : ball x₀ R ⊆ Ω) :
    Localized α x₀ Ω (F+G) := by
  have hc := regular_before h hT he
  have hk : closedBall x₀ (r+V*T) ⊆ Ω := (closedBall_subset_ball hR).trans hsub
  obtain ⟨hlθ,hlu⟩ := outside_limits ha hb hr hd hB hT hc hs hV hu hR hsub
  obtain ⟨hne,hcp,x,hx,hxx,hsu⟩ := moving_singular_set ha hb hT h he hs hV hu
  refine ⟨T,θ,u,hT,he,h,⟨B,hB,concentrated ha hb hT h he hs hV hu hΩ hk⟩,hlθ,hlu,
    hne,hcp,particle ha hb hc x₀,x,r,hr,particle_zero ha hb hT hc x₀,
    fun _ ht => particle_trajectory ha hb hc x₀ ht,hx,hsu,?_⟩
  intro y hy
  apply hk
  rw [mem_closedBall,dist_eq_norm] at hy ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub y x x₀).trans (add_le_add hy hxx)

end Gsqg.Plane.Local
