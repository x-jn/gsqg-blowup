module

public import Gsqg.Plane.Local.Infinity.Slope
public import Gsqg.Plane.Local.Particle

/-!
# The flow based at a contact time

At a putative first contact the pullback identity for the scalar
bounds the earlier weight by the current weight times the norm of
the reverse deformation. The first variation at the base time is
the spatial velocity derivative itself.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff

namespace Gsqg.Plane.Local.Infinity

variable {α A R t S s : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath} {x : E}

theorem weight_transport {Y : E → E}
    (hw : 0 < weight A R t x) (he : score A R θ t x = 1)
    (hs : score A R θ s (Y x) ≤ 1) (hy : DifferentiableAt ℝ Y x)
    (hp : (θ t : E → ℝ) = (θ s : E → ℝ) ∘ Y) :
    weight A R s (Y x) ≤ weight A R t x * ‖fderiv ℝ Y x‖ := by
  have hn := mul_nonneg hw.le (norm_nonneg (fderiv ℝ Y x))
  by_cases h : 0 ≤ weight A R s (Y x)
  · have h₁ : ‖fderiv ℝ (θ t) x‖ ≤ ‖fderiv ℝ (θ s) (Y x)‖ * ‖fderiv ℝ Y x‖ := by
      rw [hp,fderiv_comp x (((θ s).smooth 1).differentiable (by simp) (Y x)) hy]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    unfold score at he hs
    calc
      _ = weight A R s (Y x) * (weight A R t x * ‖fderiv ℝ (θ t) x‖) := by rw [he,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hw.le) h
      _ = (weight A R s (Y x) * ‖fderiv ℝ (θ s) (Y x)‖) *
          (weight A R t x * ‖fderiv ℝ Y x‖) := by ring
      _ ≤ _ := mul_le_of_le_one_left hn hs
  exact (le_of_not_ge h).trans hn

set_option maxHeartbeats 450000 in
theorem contact_lower (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (hA : 0 ≤ A) (ht : t ∈ Ioc 0 S) (hw : 0 < weight A R t x)
    (he : score A R θ t x = 1) (hm : ∀ s ∈ Icc 0 t, ∀ y, score A R θ s y ≤ 1) :
    A * (weight A R t x + R) ≤ datumSize α f + weight A R t x * ‖fderiv ℝ (u t) x‖ := by
  let p := physical ha hb h
  have ht' : t ∈ Icc 0 S := ⟨ht.1.le,ht.2⟩
  let Y : VectorPath := fun s => p.forwardE s ∘ p.backwardE t
  have hid : Y t = id := funext (p.inverseE_right t)
  have hB : ContDiff ℝ ∞ (p.backwardE t) := p.backwardE_smooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht',trivial⟩)
  have hY : ContDiffOn ℝ ∞ Y.uncurry (Icc 0 S ×ˢ univ) :=
    p.forwardE_smooth.comp (contDiff_fst.prodMk (hB.comp contDiff_snd)).contDiffOn
      (fun _ hq => ⟨hq.1,trivial⟩)
  have hJ := variational_equation h.positive h.velocitySmooth hY
    (fun y r hr => p.forwardE_trajectory (p.backwardE t y) r hr) ht' x
  have hJ₀ : fderiv ℝ (Y t) x = ContinuousLinearMap.id ℝ E := by rw [hid,fderiv_id]
  rw [hJ₀,hid,id_eq,ContinuousLinearMap.comp_id] at hJ
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  refine contact_slope (F := fun s => fderiv ℝ (Y s) x) (X := fun s => Y s x)
    hA ht.1 hw hJ₀ (hJ.mono hsub) ?_ ?_
  · intro s hs
    have hu (r) (hr : r ∈ Icc 0 S) := physical_velocity_bound ha hb h hr
    have hp := physical_step ha hb h (datumSize_nonneg ha hb f) hu (hsub hs) ht'
      (p.backwardE t x)
    rw [p.inverseE_right t x] at hp
    exact hp
  · intro s hs
    have hd : ContDiff ℝ ∞ (p.forwardE s) := p.forwardE_smooth.comp_contDiff
      ((contDiff_const (c := s)).prodMk contDiff_id) (fun _ => ⟨hsub hs,trivial⟩)
    have hd' : DifferentiableAt ℝ (Y s) x := (hd.comp hB).differentiable (by simp) x
    refine weight_transport (Y := Y s) hw he (hm s hs (Y s x)) hd' ?_
    funext y
    exact (physical_backwardE ha hb h ht' y).trans
      (physical_forwardE ha hb h (hsub hs) (p.backwardE t y)).symm

end Gsqg.Plane.Local.Infinity
