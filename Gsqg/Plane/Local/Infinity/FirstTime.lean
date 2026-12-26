module

public import Gsqg.Plane.Local.Concentration.Point
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# First contact with an expanding spatial weight

A Schwartz bound on any shorter slab forces every possible first contact
to have bounded position. This slab-dependent bound is used only to take
a minimum. The height of the resulting barrier will depend solely on
the initial data.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Gsqg.Plane.Local.Infinity

variable {A R S t : ℝ} {θ : ScalarPath}

def weight (A R t : ℝ) (x : E) : ℝ := Real.exp (-A*t) * ‖x‖ - R

def score (A R : ℝ) (θ : ScalarPath) (t : ℝ) (x : E) : ℝ :=
  weight A R t x * ‖fderiv ℝ (θ t) x‖

theorem exp_le_one (hA : 0 ≤ A) (ht : 0 ≤ t) : Real.exp (-A*t) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) ht)

theorem weight_le (hA : 0 ≤ A) (ht : 0 ≤ t) (x : E) :
    weight A R t x ≤ ‖x‖ - R :=
  sub_le_sub (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one hA ht)) le_rfl

theorem weight_step (hA : 0 ≤ A) (ht : 0 ≤ t) (x y : E) :
    weight A R t x ≤ weight A R t y + ‖y-x‖ := by
  have h₁ := mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) (Real.exp_pos (-A*t)).le
  have h₂ := mul_le_of_le_one_left (norm_nonneg (x-y)) (exp_le_one hA ht)
  unfold weight
  rw [norm_sub_rev y x]
  linarith only [h₁,h₂]

theorem large_score (hA : 0 ≤ A) (hR : 0 ≤ R) (ht : 0 ≤ t) {x : E}
    (h : 1 ≤ score A R θ t x) :
    0 < weight A R t x ∧ ‖x‖ ≤ SchwartzMap.seminorm ℝ 2 1 (θ t) := by
  have hw : 0 < weight A R t x :=
    pos_of_mul_pos_left (lt_of_lt_of_le one_pos h) (norm_nonneg _)
  have h₁ : 1 ≤ ‖x‖ * ‖fderiv ℝ (θ t) x‖ :=
    h.trans (mul_le_mul_of_nonneg_right ((weight_le hA ht x).trans (sub_le_self _ hR))
      (norm_nonneg _))
  refine ⟨hw,?_⟩
  have h₂ := SchwartzMap.le_seminorm ℝ 2 1 (θ t) x
  rw [norm_iteratedFDeriv_one] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (norm_nonneg x)]

theorem score_continuous (A R : ℝ) (hc : ContinuousOn θ (Icc 0 S)) :
    ContinuousOn (fun p : ℝ × E => score A R θ p.1 p.2) (Icc 0 S ×ˢ univ) := by
  have hθ := hc.comp (continuous_fst.continuousOn (s := Icc 0 S ×ˢ (univ : Set E)))
    (fun _ h => h.1)
  have hD := ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ E (E →L[ℝ] ℝ)).continuous
    |>.comp (SchwartzMap.fderivCLM ℝ E ℝ).continuous).comp_continuousOn hθ
  have he : ContinuousOn (fun p : ℝ × E => fderiv ℝ (θ p.1) p.2) (Icc 0 S ×ˢ univ) :=
    hD.eval continuous_snd.continuousOn
  unfold score weight
  exact ContinuousOn.mul (by fun_prop) he.norm

theorem first_contact (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hc : ContinuousOn θ (Icc 0 S))
    (h₀ : SchwartzMap.seminorm ℝ 2 1 (θ 0) ≤ R)
    (hex : ∃ t ∈ Icc 0 S, ∃ x, 1 ≤ score A R θ t x) :
    ∃ t ∈ Ioc 0 S, ∃ x, 0 < weight A R t x ∧ score A R θ t x = 1 ∧
      ∀ s ∈ Icc 0 t, ∀ y, score A R θ s y ≤ 1 := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn
    ((SchwartzMap.continuous_seminorm (𝕜 := ℝ) 2 1).comp_continuousOn hc)).bddAbove
  let D := Icc 0 S ×ˢ closedBall (0 : E) K
  let H := {p ∈ D | 1 ≤ score A R θ p.1 p.2}
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hscore := score_continuous A R hc
  have hH : IsCompact H := hD.of_isClosed_subset
    (hD.isClosed.isClosed_le (continuousOn_const (c := (1 : ℝ)))
      (hscore.mono fun _ h => ⟨h.1,trivial⟩)) (fun _ h => h.1)
  have hmem {t} (ht : t ∈ Icc 0 S) {x} (hx : 1 ≤ score A R θ t x) : (t,x) ∈ H := by
    refine ⟨⟨ht,?_⟩,hx⟩
    rw [mem_closedBall,dist_zero_right]
    exact (large_score hA hR ht.1 hx).2.trans (hK ⟨t,ht,rfl⟩)
  obtain ⟨s,hs,y,hy⟩ := hex
  obtain ⟨⟨t,x⟩,⟨⟨ht,_⟩,hx⟩,hmin⟩ := hH.exists_isMinOn ⟨_,hmem hs hy⟩ continuous_fst.continuousOn
  change t ∈ Icc 0 S at ht
  change 1 ≤ score A R θ t x at hx
  obtain ⟨hw,hx'⟩ := large_score hA hR ht.1 hx
  have hp : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro he
    subst t
    exact hw.not_ge ((weight_le hA le_rfl x).trans (sub_nonpos.mpr (hx'.trans h₀)))
  have hbound (s) (hs : s ∈ Icc 0 t) (y : E) : score A R θ s y ≤ 1 := by
    have hcl : closure (Ioo 0 t) = Icc 0 t := closure_Ioo hp.ne
    have hco : ContinuousOn (fun b => score A R θ b y) (closure (Ioo 0 t)) := by
      rw [hcl]
      exact hscore.comp (continuous_id.prodMk (continuous_const (y := y))).continuousOn
        (fun _ h => ⟨⟨h.1,h.2.trans ht.2⟩,trivial⟩)
    refine le_on_closure (s := Ioo 0 t) ?_ hco continuousOn_const (hcl.symm ▸ hs)
    intro b hb
    have hb' : b ∈ Icc 0 S := ⟨hb.1.le,hb.2.le.trans ht.2⟩
    exact le_of_not_gt fun he => hb.2.not_ge (hmin (hmem hb' he.le))
  exact ⟨t,⟨hp,ht.2⟩,x,hw,le_antisymm (hbound t (right_mem_Icc.mpr hp.le) x) hx,hbound⟩

end Gsqg.Plane.Local.Infinity
