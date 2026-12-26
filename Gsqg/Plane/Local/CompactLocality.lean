module

public import Gsqg.Plane.Local.Localization

/-!
# Localization for compact data

For a compactly supported scalar the transported exterior is zero.
The full speed bound is enough to confine all possible singular points.
This observation applies independently of the mechanism producing a
finite lifespan.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace Gsqg.Plane.Local

variable {α T S r R V : ℝ} {g : Data} {θ : ScalarPath} {u : VectorPath} {Ω : Set E}

theorem compact_separated (ha : 0 < α) (hb : α < 1) (h : Solves α g S θ u)
    (hST : S ≤ T) (hs : tsupport (g : E → ℝ) ⊆ ball 0 r)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Icc 0 S, ∀ x, ‖u t x‖ ≤ V) :
    Separated S g 0 (r+2*V*T) 1 1 0 u := by
  intro p t ht x
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro hx
    by_contra hn
    let y := p.backwardE t x
    have hy : ‖y‖ < r := by
      simpa only [mem_ball,dist_zero_right] using hs (subset_tsupport _ hn)
    have hstep (z : E) : ‖p.forwardE t z - z‖ ≤ V*T := by
      have hm := physical_step ha hb h hV hu ht (left_mem_Icc.mpr h.positive.le) z
      rw [p.forwardE_zero,id_eq,sub_zero,abs_of_nonneg ht.1] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (ht.2.trans hST) hV)
    have h₁ := hstep y
    change ‖p.forwardE t (p.backwardE t x) - y‖ ≤ V*T at h₁
    rw [p.inverseE_right t x] at h₁
    have h₂ := hstep 0
    rw [sub_zero] at h₂
    linarith only [hx,h₁,h₂,hy,norm_sub_le_norm_sub_add_norm_sub x y (p.forwardE t 0),
      norm_sub_le y (p.forwardE t 0)]
  · change ‖fderiv ℝ (fun _ : E => (0 : ℝ)) x‖ ≤ 1
    simp

theorem localized_compact (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α g θ u) (he : lifetime α g = ENNReal.ofReal T)
    (hr : 0 < r) (hs : tsupport (g : E → ℝ) ⊆ ball 0 r)
    (hΩ : IsOpen Ω) (hR : r+3*datumSize α g*T < R) (hsub : ball 0 R ⊆ Ω) :
    Localized α 0 Ω g := by
  let V := datumSize α g
  have hV : 0 ≤ V := datumSize_nonneg ha hb g
  have hc := regular_before h hT he
  have hsep : SeparatedBefore T g 0 (r+2*V*T) 1 1 0 u := by
    intro S hS hST
    exact compact_separated ha hb (hc S hS hST) hST.le hs hV
      (fun _ ht => physical_velocity_bound ha hb (hc S hS hST) ht)
  have hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V := by
    intro t ht
    obtain ⟨S,htS,hST⟩ := exists_between ht.2
    exact physical_velocity_bound ha hb (hc S (ht.1.trans_lt htS) hST) ⟨ht.1,htS.le⟩
  have hm : Maximal α (g+0) θ u := by simpa only [add_zero] using h
  have hl : lifetime α (g+0) = ENNReal.ofReal T := by simpa only [add_zero] using he
  have hR' : r+2*V*T+V*T < R := by unfold V; linarith only [hR]
  simpa only [add_zero] using localized_of_separated ha hb
    (show 0 < r+2*V*T by positivity) one_pos zero_le_one hT hm hl hsep hV hu hΩ hR' hsub

theorem compact_lifetime_localized (ha : 0 < α) (hb : α < 1) (hc : Compact g)
    (hf : lifetime α g < ⊤) :
    ∃ R : ℝ, 0 < R ∧ Localized α 0 (ball 0 R) g := by
  obtain ⟨θ,u,h⟩ := exists_maximal ha hb g
  let T := (lifetime α g).toReal
  have hT : 0 < T := ENNReal.toReal_pos h.positive.ne' hf.ne
  obtain ⟨r,hs⟩ := (show IsCompact (tsupport (g : E → ℝ)) from hc).isBounded.subset_ball 0
  have hr : 0 < max r 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hV := datumSize_nonneg ha hb g
  refine ⟨max r 1 + 3 * datumSize α g * T + 1,by positivity,?_⟩
  exact localized_compact ha hb hT h (ENNReal.ofReal_toReal hf.ne).symm hr
    (hs.trans (ball_subset_ball (le_max_left _ _))) isOpen_ball
    (lt_add_one _) (Subset.refl _)

end Gsqg.Plane.Local
