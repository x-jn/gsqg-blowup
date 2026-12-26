module

public import Gsqg.Plane.Local.SplitBasic
public import Gsqg.Plane.Local.Localized

/-!
# Gradient localization around a moving physical packet

The bounds hold uniformly over the whole family of shorter intervals.
The singular set consists of limits along sequences of points and times,
and need not contain the limiting position of the material center.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace Gsqg.Plane.Local

variable {α S t T V r δ B : ℝ} {F G : Data} {x₀ : E} {θ : ScalarPath}
    {u : VectorPath}

def SeparatedBefore (T : ℝ) (F G : Data) (r δ B : ℝ) (x₀ : E) (u : VectorPath) : Prop :=
  ∀ S : ℝ, 0 < S → S < T → Separated S F G r δ B x₀ u

theorem gradient_outside_closed (ha : 0 < α) (hb : α < 1)
    (h : Solves α (F+G) S θ u) (hs : Separated S F G r δ B x₀ u)
    (ht : t ∈ Icc 0 S) (x : E) (hx : r < ‖x - (physical ha hb h).forwardE t x₀‖) :
    ‖fderiv ℝ (θ t) x‖ ≤ B := by
  let p := physical ha hb h
  have hn : ∀ᶠ y in 𝓝 x, r < ‖y - p.forwardE t x₀‖ :=
    ((continuous_id.sub continuous_const).norm.tendsto x).eventually (Ioi_mem_nhds hx)
  have he : (θ t : E → ℝ) =ᶠ[𝓝 x] (fun y => G (p.backwardE t y)) := by
    filter_upwards [hn] with y hy
    rw [physical_backwardE ha hb h ht,add_apply,(hs p t ht y).1 hy,zero_add]
  rw [he.fderiv_eq]
  exact (hs p t ht x).2.2

theorem gradient_outside_moving (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α (F+G) T θ u) (hs : SeparatedBefore T F G r δ B x₀ u)
    (t : ℝ) (ht : t ∈ Ico 0 T) (y : E) (hy : r < ‖y - particle ha hb h x₀ t‖) :
    ‖fderiv ℝ (θ t) y‖ ≤ B := by
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  have hS := ht.1.trans_lt htS
  have ht' : t ∈ Icc 0 S := ⟨ht.1,htS.le⟩
  rw [particle_eq ha hb h x₀ hS hST ht'] at hy
  exact gradient_outside_closed ha hb (h S hS hST) (hs S hS hST) ht' y hy

theorem particle_le (ha : 0 < α) (hb : α < 1) {f : Data}
    (h : RegularBefore α f T θ u) (x₀ : E)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V)
    (ht : t ∈ Ico 0 T) : ‖particle ha hb h x₀ t - x₀‖ ≤ V*T := by
  have hT := ht.1.trans_lt ht.2
  have he := particle_step ha hb h x₀ hV hu ht (left_mem_Ico.mpr hT)
  rw [particle_zero ha hb hT h x₀,sub_zero,abs_of_nonneg ht.1] at he
  exact he.trans (mul_le_mul_of_nonneg_left ht.2.le hV)

theorem gradient_outside_ball (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α (F+G) T θ u) (hs : SeparatedBefore T F G r δ B x₀ u)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V)
    (t : ℝ) (ht : t ∈ Ico 0 T) (y : E) (hy : y ∉ closedBall x₀ (r+V*T)) :
    ‖fderiv ℝ (θ t) y‖ ≤ B := by
  apply gradient_outside_moving ha hb h hs t ht y
  rw [mem_closedBall,dist_eq_norm,not_le] at hy
  linarith only [hy,particle_le ha hb h x₀ hV hu ht,
    norm_sub_le_norm_sub_add_norm_sub y (particle ha hb h x₀ t) x₀]

theorem moving_singular_set (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α (F+G) θ u) (he : lifetime α (F+G) = ENNReal.ofReal T)
    (hs : SeparatedBefore T F G r δ B x₀ u)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V) :
    (singularSet T θ).Nonempty ∧ IsCompact (singularSet T θ) ∧
      ∃ x : E, Tendsto (particle ha hb (regular_before h hT he) x₀) (𝓝[<] T) (𝓝 x) ∧
        ‖x-x₀‖ ≤ V*T ∧ singularSet T θ ⊆ closedBall x r := by
  have hr := regular_before h hT he
  have hB := gradient_outside_ball ha hb hr hs hV hu
  obtain ⟨x,hx,hd⟩ := particle_limit ha hb hT hr x₀ hV hu
  have h₀ := hd 0 (left_mem_Ico.mpr hT)
  rw [particle_zero ha hb hT hr x₀,sub_zero] at h₀
  exact ⟨singularSet_nonempty ha hb hT h he hB (isCompact_closedBall ..),
    isCompact_singularSet hB (isCompact_closedBall ..),x,hx,h₀,
    singularSet_subset hT hx (gradient_outside_moving ha hb hr hs)⟩

theorem concentrated (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α (F+G) θ u) (he : lifetime α (F+G) = ENNReal.ofReal T)
    (hs : SeparatedBefore T F G r δ B x₀ u)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V)
    {A : Set E} (hA : IsOpen A) (hsub : closedBall x₀ (r+V*T) ⊆ A) :
    Concentrated α T B θ A := by
  have hB (t) (ht : t ∈ Ico 0 T) (x : E) (hx : x ∉ A) :=
    gradient_outside_ball ha hb (regular_before h hT he) hs hV hu t ht x (mt (@hsub x) hx)
  refine ⟨hB,tendsto_gradOn ha hb hT h he hB,?_,
    fun _ hq => localized_eLpNorm_power ha hb hT h he hB hq hA⟩
  simpa only [ENNReal.rpow_one] using localized_eLpNorm_power ha hb hT h he hB hb.le hA

end Gsqg.Plane.Local
