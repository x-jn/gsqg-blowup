module

public import Gsqg.Plane.Local.CompactLocality
public import Gsqg.Plane.Insertion.Prescribe

/-!
# Prescribed time and location for compact data

It is enough to choose a sufficiently small support and a sufficiently
small uniform amplitude before applying the homogeneous prescriptions.
The bound for the drift depends only on these two tolerances.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace Gsqg.Plane

variable {α P r R s β ε η : ℝ} {g : Data} {Ω : Set E} {p : Bool}

namespace Local

theorem compact_datum_bound (ha : 0 < α) (hb : α < 1)
    (hs : tsupport (g : E → ℝ) ⊆ ball 0 r)
    (hη : 0 < η) (hu : ∀ x, |g x| < η) :
    datumSize α g ≤ max 1 (velocityConstant α * (1 + volume.real (ball (0 : E) r))) * η := by
  have hs' : SchwartzMap.seminorm ℝ 0 0 g ≤ η := by
    apply SchwartzMap.seminorm_le_bound ℝ 0 0 g hη.le
    intro x
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (hu x).le
  have hi : (∫ y, ‖g y‖) ≤ volume.real (ball (0 : E) r) * η := by
    have he (x : E) (hx : x ∉ ball 0 r) : ‖g x‖ = 0 := by
      apply norm_eq_zero.mpr
      by_contra hn
      exact hx (hs (subset_tsupport _ hn))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
    refine (setIntegral_mono_on (g.integrable.norm.integrableOn)
      (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
      (g := fun _ => η) (fun x _ => ?_)).trans_eq ?_
    · simpa only [Real.norm_eq_abs] using (hu x).le
    · rw [setIntegral_const,smul_eq_mul]
  rw [datumSize,max_mul_of_nonneg _ _ hη.le,one_mul]
  refine max_le_max hs' ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hs' hi) (velocityConstant_pos ha hb).le).trans_eq ?_
  ring

theorem compact_localization_budget (ha : 0 < α) (hb : α < 1)
    (hP : 0 < P) (hε : 0 < ε) (hr : 0 < r) (hΩ : IsOpen Ω) (hx : 0 ∈ Ω) :
    ∃ d η : ℝ, 0 < d ∧ d ≤ r ∧ 0 < η ∧ η ≤ ε ∧ ∀ f : Data,
      tsupport (f : E → ℝ) ⊆ ball 0 d → (∀ x, |f x| < η) → AtTime α P f →
      Localized α 0 Ω f := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  let d := min r (R/2)
  have hd : 0 < d := lt_min hr (half_pos hR)
  let C := max 1 (velocityConstant α * (1 + volume.real (ball (0 : E) d)))
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  let η := min ε (R/(12*C*P))
  have hη : 0 < η := lt_min hε (by positivity)
  refine ⟨d,η,hd,min_le_left _ _,hη,min_le_left _ _,?_⟩
  rintro f hs hu ⟨he,θ,u,hm⟩
  have h₁ : datumSize α f ≤ C*η := compact_datum_bound ha hb hs hη hu
  have h₂ : η*(12*C*P) ≤ R := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : d ≤ R/2 := min_le_right _ _
  exact localized_compact ha hb hP hm he hd hs hΩ
    (by linarith only [hR,h₂,h₃,mul_le_mul_of_nonneg_right h₁ hP.le]) hsub

end Local

private theorem relaxed_tolerances (hη : η ≤ ε) (hs : Small s η g) (hh : HolderSmall β η g) :
    Small s ε g ∧ HolderSmall β ε g := by
  obtain ⟨F,hF,hL⟩ := hs
  exact ⟨⟨F,hF,hL.trans_le hη⟩,fun x => (hh.1 x).trans_le hη,
    fun x y => (hh.2 x y).trans (mul_le_mul_of_nonneg_right hη (by positivity))⟩

theorem AStatement.prescribe_localized (h : AStatement) (ha : 0 < α) (hb : α < 1)
    (hs : s < 1+α) (hβ : 0 < β) (hl : β < α) (hε : 0 < ε)
    (ht : 0 < P) (hr : 0 < r) (hΩ : IsOpen Ω) (hx : 0 ∈ Ω) :
    ∃ g : Data, Peak g ∧ tsupport (g : E → ℝ) ⊆ ball 0 r ∧
      Small s ε g ∧ HolderSmall β ε g ∧ AtTime α P g ∧ Local.Localized α 0 Ω g := by
  obtain ⟨d,η,hd,hdr,hη,hηε,hc⟩ := Local.compact_localization_budget ha hb ht hε hr hΩ hx
  obtain ⟨g,hp,hg,hsmall,hh,hP⟩ := h.prescribe_small ha hb hs hβ hl hη ht hd
  obtain ⟨hu,hv⟩ := relaxed_tolerances hηε hsmall hh
  exact ⟨g,hp,hg.trans (ball_subset_ball hdr),hu,hv,hP,hc g hg hh.1 hP⟩

theorem BStatement.prescribe_localized (h : BStatement p) (ha : 0 < α) (hb : α < 1)
    (hs : s < 1+α) (hβ : 0 < β) (hl : β < α) (hε : 0 < ε)
    (ht : 0 < P) (hr : 0 < r) (m : ℕ) (hΩ : IsOpen Ω) (hx : 0 ∈ Ω) :
    ∃ g : Data, Parity p g ∧ Compact g ∧ tsupport (g : E → ℝ) ⊆ ball 0 r ∧
      Moments m g ∧ Small s ε g ∧ HolderSmall β ε g ∧ AtTime α P g ∧
      Local.Localized α 0 Ω g := by
  obtain ⟨d,η,hd,hdr,hη,hηε,hc⟩ := Local.compact_localization_budget ha hb ht hε hr hΩ hx
  obtain ⟨g,hp,hk,hg,hm,hsmall,hh,hP⟩ := h.prescribe_small ha hb hs hβ hl hη ht hd m
  obtain ⟨hu,hv⟩ := relaxed_tolerances hηε hsmall hh
  exact ⟨g,hp,hk,hg.trans (ball_subset_ball hdr),hm,hu,hv,hP,hc g hg hh.1 hP⟩

end Gsqg.Plane
