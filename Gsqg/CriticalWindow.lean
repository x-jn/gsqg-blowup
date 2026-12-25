module

public import Gsqg.CriticalBand

@[expose] public section

/-!
# Shear variation of the critical frequency and the stable window

The two-sided shift in Lemma 2.4(iv) follows from finite differences.
No regularity of κc in the shear is assumed. Constants do not depend on
the front or the shear.
-/

noncomputable section
open scoped InnerProductSpace Topology
open Filter Set MeasureTheory
open Gsqg.Coercivity Gsqg.Dispersion Gsqg.CriticalBand
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.FrozenKernel Gsqg.FrozenParam

namespace Gsqg.CriticalWindow

variable {F : Front} {α B B' x y ρ L : ℝ}

theorem coord_bounds (F : Front) (v : H F) :
    3/4 * ‖v‖ ^ 2 ≤ form (shear F) v ∧ form (shear F) v ≤ 5/4 * ‖v‖ ^ 2 := by
  refine ⟨mult_lower F (coordinate F) (fun _ hx => (slab F hx).1) v, ?_⟩
  rw [shear, mult_form, norm_sq_integral, ← integral_const_mul]
  apply integral_mono_ae (mult_integrable F _ v) ((sq_integrable F v).const_mul _)
  filter_upwards [ae_plus F] with t ht
  exact mul_le_mul_of_nonneg_right (slab F ht).2 (sq_nonneg _)

section Operators

variable (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B) (hb' : 0 ≤ B')

theorem form_shift (F : Front) (hx : 0 < x) (v : H F) :
    form (D F (input ha h1 hb' x)) v = form (D F (input ha h1 hb x)) v +
      (B'-B) * form (shear F) v := by
  have he : D F (input ha h1 hb' x) = D F (input ha h1 hb x) + (B'-B) • shear F := by
    have hs : (B'-B) • shear F = B' • shear F - B • shear F := by
      apply ContinuousLinearMap.ext
      intro w
      change (B'-B) • shear F w = B' • shear F w - B • shear F w
      exact sub_smul ..
    rw [D_eq_family ha h1 hb' F hx, D_eq_family ha h1 hb F hx, family, family, hs]
    dsimp only
    abel
  rw [he, form]
  change (⟪v,D F (input ha h1 hb x) v + (B'-B) • shear F v⟫_ℂ).re = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_add_right, inner_smul_right, Complex.add_re,
    Complex.mul_re, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Shear variation of the spectral infimum, including frequencies at
which no ground-state eigenvector need exist. -/
theorem m_shift (F : Front) (hx : 0 < x) (hbb : B ≤ B') :
    3/4 * (B'-B) ≤ m F (input ha h1 hb' x) - m F (input ha h1 hb x) ∧
    m F (input ha h1 hb' x) - m F (input ha h1 hb x) ≤ 5/4 * (B'-B) := by
  let P := input ha h1 hb x
  let P' := input ha h1 hb' x
  constructor
  · rw [le_sub_iff_add_le]
    apply (le_inf_iff (unit F) (D_sa F P')).mpr
    intro v
    have ht : m F P * ‖v‖^2 ≤ form (D F P) v := inf_form (unit F) (D_sa F P) v
    have hl := mul_le_mul_of_nonneg_left (coord_bounds F v).1 (sub_nonneg.mpr hbb)
    have he : form (D F P') v = form (D F P) v + (B'-B) * form (shear F) v :=
      form_shift ha h1 hb hb' F hx v
    change (3/4 * (B'-B) + m F P) * ‖v‖ ^ 2 ≤ _
    linarith only [ht,hl,he]
  · rw [sub_le_comm]
    apply (le_inf_iff (unit F) (D_sa F P)).mpr
    intro v
    have ht : m F P' * ‖v‖^2 ≤ form (D F P') v := inf_form (unit F) (D_sa F P') v
    have hl := mul_le_mul_of_nonneg_left (coord_bounds F v).2 (sub_nonneg.mpr hbb)
    have he : form (D F P') v = form (D F P) v + (B'-B) * form (shear F) v :=
      form_shift ha h1 hb hb' F hx v
    change (m F P' - 5/4 * (B'-B)) * ‖v‖ ^ 2 ≤ _
    linarith only [ht,hl,he]

end Operators

/-- Linear control of differences of the negative power on any interval
with fixed upper endpoint. -/
theorem power_linear (ha : 0 < α) (h1 : α < 1) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ ρ) :
    ((1-α) * ρ ^ (α-2)) * (y-x) ≤ x ^ (α-1) - y ^ (α-1) := by
  have hy' := hx.trans_le hxy
  have hr := hy'.trans_le hy
  have hh := (power_window ha h1 hx hxy).1
  rw [show -(1-α) = α-1 by ring] at hh
  apply le_trans _ hh
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h1.le)
  rw [show α-2 = α-1-1 by ring, Real.rpow_sub_one hr.ne', div_mul_eq_mul_div, mul_div_assoc,
    show 1 - x/y = (y-x)/y by rw [sub_div, div_self hy'.ne']]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx (hxy.trans hy) (sub_nonpos.mpr h1.le))
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy' hy)
    (div_nonneg (sub_nonneg.mpr hxy) hr.le) (Real.rpow_nonneg hx.le _)

/-- Canonical threshold, extended by its value at B = 0 to the negative
half-line solely to give a total function. -/
def critical (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (B : ℝ) : ℝ :=
  if hb : 0 ≤ B then (threshold ha h1 hb h).choose else (threshold ha h1 (le_refl 0) h).choose

theorem critical_spec (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (hb : 0 ≤ B) :
    Crossing F ha h1 hb (critical ha h1 h B) := by
  rw [critical, dite_eq_left hb]
  exact (threshold ha h1 hb h).choose_spec

theorem critical_le (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (hb : 0 ≤ B)
    (hr : 0 < ρ) (hr' : 2 * (g α * ρ ^ (α-1)) < 4*d₀ α) :
    critical ha h1 h B ≤ ρ := by
  have hh := m_high ha h1 hb F (h.small ha h1) hr hr'
  exact le_of_not_gt fun he => hh.not_ge ((critical_spec ha h1 h hb).left ρ ⟨hr,he⟩).le

theorem critical_decreases (ha : 0 < α) (h1 : α < 1) (h : Thin α F) :
    StrictAntiOn (critical ha h1 h) (Ici 0) := by
  intro b hb b' hb' hbb
  have h₁ := critical_spec ha h1 h hb
  have h₂ := critical_spec ha h1 h hb'
  have ht := (m_shift ha h1 hb hb' F h₂.pos hbb.le).1
  rw [h₂.zero, zero_sub] at ht
  have hn := neg_pos.mp ((mul_pos (by norm_num : (0:ℝ)<3/4) (sub_pos.mpr hbb)).trans_le ht)
  by_contra! he
  rcases he.eq_or_lt with he | he
  · rw [← he,h₁.zero] at hn
    exact lt_irrefl _ hn
  · exact hn.not_ge (h₁.right _ he).le

/-- Both bounds of the shear shift in 2.4(iv), in fact for any pair of
ordered nonnegative shear parameters. -/
theorem critical_shift (ha : 0 < α) (h1 : α < 1) (h : Thin α F)
    (hb : 0 ≤ B) (hbb : B ≤ B') (hr : critical ha h1 h B ≤ ρ) :
    let z := critical ha h1 h B' ^ (α-1) - critical ha h1 h B ^ (α-1)
    (3/4) / upper α * (B'-B) ≤ z ∧ z ≤ (5/4) / lower α ρ * (B'-B) := by
  have h₁ := critical_spec ha h1 h hb
  have hb' := hb.trans hbb
  have h₂ := critical_spec ha h1 h hb'
  have hm := (critical_decreases ha h1 h).antitoneOn hb hb' hbb
  have ht := m_shift ha h1 hb hb' F h₂.pos hbb
  rw [h₂.zero, zero_sub] at ht
  have hn := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (sub_nonneg.mpr hbb)).trans ht.1
  have he := h₁.left_difference hr h₂.pos hm
  rw [abs_of_nonpos (neg_nonneg.mp hn)] at he
  dsimp only
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (upper_pos h1)]
    linarith only [he.2,ht.1]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (lower_pos h1 ρ)]
    linarith only [he.1,ht.2]

theorem critical_lipschitz (ha : 0 < α) (h1 : α < 1) :
    ∃ K : NNReal, ∀ F, ∀ h : Thin α F, LipschitzOnWith K (critical ha h1 h) (Ici 0) := by
  obtain ⟨R,hR,high⟩ := high_scale ha h1
  let a := (1-α) * R ^ (α-2)
  have hap : 0 < a := mul_pos (sub_pos.mpr h1) (Real.rpow_pos_of_pos hR _)
  let b := (5/4) / lower α R
  have hbp : 0 < b := div_pos (by norm_num) (lower_pos h1 R)
  refine ⟨⟨b/a,(div_pos hbp hap).le⟩,?_⟩
  intro F h
  have hmono := (critical_decreases ha h1 h).antitoneOn
  have hd (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      dist (critical ha h1 h x) (critical ha h1 h y) ≤ b/a * dist x y := by
    have hr := critical_le ha h1 h hx hR (high R le_rfl)
    have hy := hx.trans hxy
    have ht := hmono hx hy hxy
    have hl := power_linear ha h1 (critical_spec ha h1 h hy).pos ht hr
    have hu := (critical_shift ha h1 h hx hxy hr).2
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy), div_mul_eq_mul_div, le_div_iff₀ hap, mul_comm _ a]
    exact hl.trans hu
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hd x y hx hxy
  · rw [dist_comm, dist_comm x y]
    exact hd y x hy hyx

theorem critical_continuous (ha : 0 < α) (h1 : α < 1) (h : Thin α F) :
    ContinuousOn (critical ha h1 h) (Ici 0) := by
  obtain ⟨_,hk⟩ := critical_lipschitz ha h1
  exact (hk F h).continuousOn

/-- Coefficient for the stable side. The second term handles a bottom
which has risen above the range of the low-mode estimates. -/
def stable (α ρ : ℝ) := min (lower α ρ) (2 * d₀ α / critHigh α)

theorem stable_pos (ha : 0 < α) (h1 : α < 1) (ρ : ℝ) : 0 < stable α ρ :=
  lt_min (lower_pos h1 ρ) (div_pos (mul_pos zero_lt_two (d₀_pos ha h1)) (critHigh_pos ha h1))

variable {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B}

/-- Lemma 2.4(v), stable half of the comparison with the singular power. -/
theorem right_power (h : Crossing F ha h1 hb L) (hl : L ≤ x) (hr : x ≤ ρ) :
    stable α ρ * (L ^ (α-1) - x ^ (α-1)) ≤ m F (input ha h1 hb x) ∧
    m F (input ha h1 hb x) ≤ upper α * (L ^ (α-1) - x ^ (α-1)) := by
  have hx := h.pos.trans_le hl
  have hp : 0 < 2*d₀ α*(1+B) := by have := d₀_pos ha h1; positivity
  have hdiff := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos h.pos hl (sub_nonpos.mpr h1.le))
  have hu := m_growth ha h1 hb h.thin h.pos hl (h.zero.trans_lt hp)
  rw [h.zero, sub_zero] at hu
  refine ⟨?_,hu⟩
  rcases lt_or_ge (m F (input ha h1 hb x)) (2*d₀ α*(1+B)) with hm | hm
  · have ht := m_increase ha h1 hb h.thin h.pos hl hr hm
    rw [h.zero, sub_zero] at ht
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) hdiff) ht
  · have hc := critHigh_pos ha h1
    have hd := d₀_pos ha h1
    calc
      _ ≤ (2*d₀ α / critHigh α) * (L ^ (α-1) - x ^ (α-1)) :=
        mul_le_mul_of_nonneg_right (min_le_right ..) hdiff
      _ ≤ (2*d₀ α / critHigh α) * (critHigh α * (1+B)) :=
        mul_le_mul_of_nonneg_left ((sub_le_self _ (Real.rpow_nonneg hx.le _)).trans h.powers.2)
          (by positivity)
      _ = 2*d₀ α*(1+B) := by rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
      _ ≤ _ := hm

theorem low_negative (h : Crossing F ha h1 hb L) (hr : L ≤ ρ)
    (hx : 0 < x) (hl : x ≤ 2/3 * L) :
    m F (input ha h1 hb x) ≤ -(lower α ρ * (1-α) / 3) * x ^ (α-1) := by
  have hw : x ∈ Ioo 0 L := ⟨hx, by linarith [h.pos]⟩
  have ht := ((h.bottom hr).scale x hw).1
  rw [abs_of_neg (h.left x hw), show -(1-α) = α-1 by ring] at ht
  have hs : 1/3 ≤ 1 - x/L := by linarith [(div_le_iff₀ h.pos).mpr hl]
  have hc := mul_pos (lower_pos h1 ρ) (sub_pos.mpr h1)
  have hh := mul_le_mul_of_nonneg_left hs (mul_pos hc (Real.rpow_pos_of_pos hx (α-1))).le
  linarith only [ht,hh]

/-- Stable-side linear growth up to a fixed frequency cap. -/
theorem right_linear (h : Crossing F ha h1 hb L) (hl : L ≤ x) (hr : x ≤ ρ) :
    stable α ρ * ((1-α) * ρ ^ (α-2)) * (x-L) ≤ m F (input ha h1 hb x) := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (power_linear ha h1 h.pos hl hr)
    (stable_pos ha h1 ρ).le).trans (right_power h hl hr).1

/-- Linear comparison on a compact window away from zero. -/
theorem near_bounds (h : Crossing F ha h1 hb L) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Icc r ρ) (hl : L ∈ Icc r ρ) :
    stable α ρ * ((1-α) * ρ ^ (α-2)) * |x-L| ≤ |m F (input ha h1 hb x)| ∧
    |m F (input ha h1 hb x)| ≤ upper α * (r ^ (α-1) / r) * |x-L| := by
  have hu (u v : ℝ) (hr' : r ≤ u) (hu' : u ≤ v) :
      u ^ (α-1) - v ^ (α-1) ≤ (r ^ (α-1) / r) * (v-u) := by
    have hp := hr.trans_le hr'
    have hv := hp.trans_le hu'
    have hh := (power_window ha h1 hp hu').2
    rw [show -(1-α) = α-1 by ring, show 1-u/v = (v-u)/v by rw [sub_div,div_self hv.ne'],
      ← mul_div_assoc, ← div_mul_eq_mul_div] at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (div_le_div₀ (Real.rpow_nonneg hr.le _)
      (Real.rpow_le_rpow_of_nonpos hr hr' (sub_nonpos.mpr h1.le))
      hr (hr'.trans hu')) (sub_nonneg.mpr hu')
  rcases le_total x L with hxl | hlx
  · have hp := hr.trans_le hx.1
    rw [abs_sub_comm x L, abs_of_nonneg (sub_nonneg.mpr hxl)]
    have hd := h.left_difference hl.2 hp hxl
    rw [mul_assoc, mul_assoc (upper α)]
    exact ⟨(mul_le_mul (min_le_left ..) (power_linear ha h1 hp hxl hl.2)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (Real.rpow_nonneg (h.pos.trans_le hl.2).le _))
        (sub_nonneg.mpr hxl)) (lower_pos h1 ρ).le).trans hd.1,
      hd.2.trans (mul_le_mul_of_nonneg_left (hu x L hx.1 hxl) (upper_pos h1).le)⟩
  · have hn : 0 ≤ m F (input ha h1 hb x) := by
      rcases hlx.eq_or_lt with rfl | h'
      · exact h.zero.ge
      · exact (h.right x h').le
    rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hlx), mul_assoc (upper α)]
    exact ⟨right_linear h hlx hx.2,(right_power h hlx hx.2).2.trans
      (mul_le_mul_of_nonneg_left (hu L x hl.1 hlx) (upper_pos h1).le)⟩

/-- The stable gap persists beyond the finite comparison window. If x
remains in Ω, compare at L+δ. Otherwise the defining height of Ω suffices. -/
theorem stable_gap (ha : 0 < α) (h1 : α < 1) :
    ∃ c > 0, ∀ F, ∀ h : Thin α F, ∀ δ ∈ Ioc (0:ℝ) 1,
      ∀ x ≥ critical ha h1 h 0 + δ, ∀ B, ∀ hb : 0 ≤ B, ∀ v,
      c * δ * (1+B) * ‖v‖ ^ 2 ≤ form (D F (input ha h1 hb x)) v := by
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  let ρ := R + 1
  let a := stable α ρ * ((1-α) * ρ ^ (α-2))
  let c := min a (min (2*d₀ α) (3/4))
  have hp : 0 < ρ := by unfold ρ; positivity
  have hap : 0 < a := mul_pos (stable_pos ha h1 ρ)
    (mul_pos (sub_pos.mpr h1) (Real.rpow_pos_of_pos hp _))
  have hc : 0 < c := lt_min hap (lt_min (mul_pos zero_lt_two (d₀_pos ha h1)) (by norm_num))
  refine ⟨c,hc,?_⟩
  intro F h δ hδ x hx B hb v
  let L := critical ha h1 h 0
  have h₀ := critical_spec ha h1 h (le_refl 0)
  have hL : L ≤ R := critical_le ha h1 h (le_refl 0) hR (hhi R le_rfl)
  have hL' : 0 < L + δ := add_pos h₀.pos hδ.1
  have hlin : c * δ ≤ m F (input ha h1 (le_refl 0) (L+δ)) := by
    have hq := right_linear h₀ (show L ≤ L+δ by linarith [hδ.1])
      (show L+δ ≤ ρ from add_le_add hL hδ.2)
    change a * (L+δ-L) ≤ _ at hq
    rw [add_sub_cancel_left] at hq
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) hδ.1.le).trans hq
  have hbase : c * δ ≤ m F (input ha h1 (le_refl 0) x) := by
    rcases lt_or_ge (m F (input ha h1 (le_refl 0) x)) (2*d₀ α*(1+0)) with hm | hm
    · have ht := m_increase ha h1 (le_refl 0) h hL' hx le_rfl hm
      have hn := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hL' hx (sub_nonpos.mpr h1.le))
      exact hlin.trans (sub_nonneg.mp ((mul_nonneg (lower_pos h1 x).le hn).trans ht))
    · rw [add_zero,mul_one] at hm
      exact (mul_le_of_le_one_right hc.le hδ.2).trans
        (((min_le_right ..).trans (min_le_left ..)).trans hm)
  have ht := (m_shift ha h1 (le_refl 0) hb F (hL'.trans_le hx) hb).1
  have hco : c * δ ≤ 3/4 := (mul_le_of_le_one_right hc.le hδ.2).trans
    ((min_le_right ..).trans (min_le_right ..))
  have hlast : c * δ * (1+B) ≤ m F (input ha h1 hb x) := by
    linarith only [ht,hbase,mul_le_mul_of_nonneg_right hco hb]
  exact (mul_le_mul_of_nonneg_right hlast (sq_nonneg _)).trans (inf_form (unit F) (D_sa F _) v)

end Gsqg.CriticalWindow
