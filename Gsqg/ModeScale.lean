module

public import Gsqg.FrozenProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section

/-!
# Quantitative unstable modes on the actual positive front

This file supplies the small transverse residual for K in (fr:elem)(iii),
the projected lower bound of (fr:K)(ii) and the scale and complementary
energy bounds of (fr:spec)(iii)–(iv). The estimates are uniform in the
shear, frequency and profile, at fixed exponent and sufficiently small
thickness. The same real, phase-fixed pair is used in all the estimates.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder ComplexConjugate Topology

namespace Gsqg.ModeScale

open Weighted WeightedBlock Coercivity

section Physical

variable (F : Front) (r : Regime) {a b : ℝ}

lemma correction_lip (ha : 0 < a) (hb : 0 < b) (hR : CorrectionBounds r.α a b)
    {v w : ℝ} (hv : v ∈ Icc 0 3) (hw : w ∈ Icc 0 3) :
    |FrozenKernel.R r.α r.κ v - FrozenKernel.R r.α r.κ w| ≤
      b * r.κ ^ (1+r.α) * 3 * |v-w| := by
  have h (x y : ℝ) (hx : x ∈ Icc 0 3) (hy : y ∈ Icc 0 3) (hxy : x < y) :
      |FrozenKernel.R r.α r.κ x - FrozenKernel.R r.α r.κ y| ≤
        b * r.κ ^ (1+r.α) * 3 * |y-x| := by
    obtain ⟨hl,hu⟩ := correction_slope r ha hb
      ((FrozenKernel.R_C1 r.hα r.h1 r.hk).differentiable one_ne_zero) hR hx.1 hxy hy.2
    have hp := (mul_nonneg (mul_nonneg (mul_pos ha (low_pos (physical r))).le hx.1)
      (sub_nonneg.mpr hxy.le)).trans hl
    rwa [abs_of_nonneg hp, abs_of_pos (sub_pos.mpr hxy)]
  rcases lt_trichotomy v w with hlt | rfl | hgt
  · rw [abs_sub_comm v]
    exact h v w hv hw hlt
  · simp
  · rw [abs_sub_comm (FrozenKernel.R _ _ v)]
    exact h w v hw hv hgt

lemma corr_pair (x y : ℝ) :
    M (physical r).G₀ (-1) x y - M (physical r).G (-1) x y =
    FrozenKernel.R r.α r.κ |x-y| - FrozenKernel.R r.α r.κ (x+y) := by
  simp only [physical, minus_eq, FrozenKernel.R]
  ring

/-- The small factor κ^(1+α) is kept when moving the singular argument
past zero, by using the even kernel on the absolute separation. -/
lemma corr_oscillation (ha : 0 < a) (hb : 0 < b) (hR : CorrectionBounds r.α a b)
    {x y : ℝ} (hx : x ∈ plus F) (hy : y ∈ plus F) :
    let P := physical r
    |(M P.G₀ (-1) x y - M P.G (-1) x y) -
      (M P.G₀ (-1) 1 y - M P.G (-1) 1 y)| ≤
      (2 + 6*b) * error r.α F.ε * low P := by
  intro P
  have he := F.small.1.trans_le (thin_error F r)
  by_cases hk : 1 ≤ r.κ ^ (1+r.α)
  · rw [show low P = 1 from min_eq_left hk, mul_one, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    have h₀ := oscillation F r (le_refl 0) (s := -1) (by norm_num) hx y
    have h₁ := oscillation F r r.hk.le (s := -1) (by norm_num) hx y
    change |M P.G₀ (-1) x y - M P.G₀ (-1) 1 y| ≤ _ at h₀
    change |M P.G (-1) x y - M P.G (-1) 1 y| ≤ _ at h₁
    linarith only [h₀,h₁,mul_pos hb he]
  rw [show low P = r.κ ^ (1+r.α) from min_eq_right (le_of_not_ge hk)]
  dsimp only [P]
  rw [corr_pair, corr_pair, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  have hmem (z : ℝ) (hz : z ∈ plus F) : |z-y| ∈ Icc (0:ℝ) 3 ∧ z+y ∈ Icc (0:ℝ) 3 := by
    obtain ⟨h₁,h₂,h₃⟩ := separation F hz hy
    exact ⟨⟨abs_nonneg _, by linarith⟩, by constructor <;> linarith⟩
  have h₀ := correction_lip r ha hb hR (hmem x hx).1 (hmem 1 (one_mem F)).1
  have h₁ := correction_lip r ha hb hR (hmem x hx).2 (hmem 1 (one_mem F)).2
  have hx' : |x-1| ≤ error r.α F.ε :=
    le_trans (abs_le.mpr ⟨by linarith [show 1-F.ε ≤ x from hx.1],
      by linarith [show x ≤ 1+F.ε from hx.2]⟩) (thin_error F r)
  have hsub := abs_abs_sub_abs_le_abs_sub (x-y) (1-y)
  rw [sub_sub_sub_cancel_right] at hsub
  rw [add_sub_add_right_eq_sub] at h₁
  have hp := Real.rpow_pos_of_pos r.hk (1+r.α)
  have hbp : 0 ≤ b * r.κ ^ (1+r.α) * 3 := by positivity
  linarith only [h₀.trans (mul_le_mul_of_nonneg_left (hsub.trans hx') hbp),
    h₁.trans (mul_le_mul_of_nonneg_left hx' hbp), mul_pos he hp]

/-- Lemma 2.2(iii), with an explicit factor multiplying the thickness error. -/
theorem gamma_oscillation (ha : 0 < a) (hb : 0 < b) (hR : CorrectionBounds r.α a b)
    (x : ℝ) (hx : x ∈ plus F) :
    let P := physical r
    let γ := gamma F (U F P) (kernel F P.G (-1))
    |γ x - γ 1| ≤ (2 + 6*b) * error r.α F.ε * θ P := by
  intro P γ
  have h := average_osc F ((M_right P.G₀ (-1) x).sub (M_right P.G (-1) x))
    ((M_right P.G₀ (-1) 1).sub (M_right P.G (-1) 1))
    (fun _ hy => corr_oscillation F r ha hb hR hx hy)
  simp only [Pi.sub_def] at h
  have he := F.small.1.trans_le (thin_error F r)
  have hx' : |x-1| ≤ error r.α F.ε :=
    le_trans (abs_le.mpr ⟨by linarith [show 1-F.ε ≤ x from hx.1],
      by linarith [show x ≤ 1+F.ε from hx.2]⟩) (thin_error F r)
  dsimp only [γ,U]
  rw [gamma_formula,gamma_formula,add_sub_add_comm, ← mul_sub, θ, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ h)
  rw [abs_mul, abs_of_nonneg P.hB, mul_comm]
  exact mul_le_mul_of_nonneg_right (hx'.trans (le_mul_of_one_le_left he.le
    (by linarith))) P.hB

theorem K_residual (ha : 0 < a) (hb : 0 < b) (hR : CorrectionBounds r.α a b) :
    ‖cut (profile F) (K F (physical r) (profile F))‖ ≤
      (2 + 6*b) * error r.α F.ε * θ (physical r) :=
  K_profile_projection F _ _ (kernel_symmetric F _ _) (gamma_oscillation F r ha hb hR)

/-- Lower bound for the weight in the Dirichlet integral at κ ≤ 1. -/
def edgeMin (α : ℝ) := FrozenKernel.G α 1 (1/2) - FrozenKernel.G α 1 (3/2)

lemma edgeMin_pos {α : ℝ} (ha : 0 < α) (h1 : α < 1) : 0 < edgeMin α :=
  sub_pos.mpr (FrozenKernel.G_strictAntiOn ha h1 zero_le_one
    (show (1/2 : ℝ) ∈ Ici 0 by norm_num) (show (3/2 : ℝ) ∈ Ici 0 by norm_num) (by norm_num))

lemma edge_lower (hk : r.κ ≤ 1) {x y : ℝ} (hx : x ∈ plus F) (hy : y ∈ plus F) :
    edgeMin r.α ≤ M (physical r).G (-1) x y := by
  obtain ⟨h₁,h₂,_⟩ := separation F hx hy
  have h := FrozenKernel.G_diff_antitone r.hα r.h1 (abs_nonneg (x-y))
    (show |x-y| ≤ x+y by linarith) (mem_Ici.mpr r.hk.le) (mem_Ici.mpr zero_le_one) hk
  have hw := FrozenKernel.G_antitoneOn r.hα r.h1 zero_le_one
  simp only [physical, minus_eq]
  refine le_trans ?_ h
  exact sub_le_sub (hw (mem_Ici.mpr (abs_nonneg _)) (by norm_num) h₁)
    (hw (by norm_num) (mem_Ici.mpr (by linarith)) h₂)

lemma form_cut (f : H F) : form (cut (profile F)) f = ‖cut (profile F) f‖ ^ 2 := by
  have hs := inner_cut (cut_perp (unit F) f) f
  rw [form, norm_sq_eq_re_inner (𝕜 := ℂ), hs, ← inner_conj_symm, Complex.conj_re]
  rfl

variable {d c C δ : ℝ} (h : Bounds F (physical r) d c C δ)
include h

/-- Lemma 2.3(ii), retaining the full projected lower bound at low frequency. -/
theorem projected_lower (f : H F) :
    min c (edgeMin r.α) / 2 *
      ((1+r.B) * ‖cut (profile F) f‖ ^ 2 + θ (physical r) * ‖f‖ ^ 2) ≤
      form (K F (physical r)) f := by
  rw [← form_cut]
  refine Weighted.K_lower F _ _ (θ := θ (physical r)) (kernel_symmetric F _ _) (le_min h.hc.le
    (edgeMin_pos r.hα r.h1).le) r.hB (le_add_of_nonneg_right (low_pos (physical r)).le)
    (fun x hx => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (θ_pos (physical r)).le)
      (gamma_bounds F _ h x hx).1) ?_ f
  rcases le_total r.κ 1 with hk | hk
  · exact Or.inl (fun _ hx _ hy => (min_le_right _ _).trans (edge_lower F r hk hx hy))
  · have hp := Real.one_le_rpow hk (show 0 ≤ 1+r.α by linarith [r.hα])
    exact Or.inr ⟨by rw [θ, add_comm, show low (physical r) = 1 from min_eq_left hp]; rfl,
      h.nonnegative⟩

end Physical

/-- Estimates for K and D before the unstable eigenpair is introduced. -/
structure Control (F : Front) (P : Data) (d c C δ k L : ℝ) : Prop where
  bounds : Bounds F P d c C δ
  hk : 0 < k
  hL : 0 < L
  projected : ∀ f, k * ((1+P.B) * ‖cut (profile F) f‖ ^ 2 + θ P * ‖f‖ ^ 2) ≤
      form (K F P) f
  smallK : ‖cut (profile F) (K F P (profile F))‖ ≤ L * δ * θ P
  multNorm : ‖mult F (U F P)‖ ≤ C * (1+P.B)
  normK : ‖K F P‖ ≤ C * (1+P.B)
  upperD : ∀ f, form (D F P) f ≤ C * (1+P.B) * ‖f‖ ^ 2

section PhysicalControl

variable (F : Front) (r : Regime) {a b d c C δ : ℝ}

theorem signed_nonneg (s : ℝ) (hs : s = 1 ∨ s = -1) :
    0 ≤ T F (physical r) s := by
  have hs' : IsSelfAdjoint (T F (physical r) s) :=
    operator_selfAdjoint F _ (real_symmetry F _ (kernel_symmetric F _ _))
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨hs', fun f => ?_⟩)
  have he := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs'
  change 0 ≤ (⟪T F (physical r) s f, f⟫_ℂ).re
  rw [he.apply_clm]
  by_cases hf : f = 0
  · simp [hf]
  · exact (FrozenProjection.T_pos F r s hs f hf).le

variable (h : Bounds F (physical r) d c C δ)
include h

lemma mult_norm (hC : D₀ r.α ≤ C) : ‖mult F (U F (physical r))‖ ≤ C * (1+r.B) := by
  have hc : 0 < C := by linarith [h.hC]
  have hp := r.hB
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mult_ae F (U F (physical r)) f, ae_plus F] with x hx hmem
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hl := U_lower F _ h x hmem
  have := h.hd
  have := (physical r).hB
  rw [abs_of_nonneg ((show 0 ≤ 4*d*(1+(physical r).B) by positivity).trans hl)]
  have he := (average_bounds F (M_right (physical r).G₀ (-1) x)
    (fun _ hy => base_bounds F r hmem hy)).2
  change r.B*x + average F (M (physical r).G₀ (-1) x) ≤ _
  linarith only [he.trans hC, mul_le_mul_of_nonneg_left ((slab F hmem).2.trans h.hC) hp]

theorem physical_control (ha : 0 < a) (hb : 0 < b) (hR : CorrectionBounds r.α a b)
    (hC : D₀ r.α ≤ C) (hδ : error r.α F.ε ≤ δ) :
    Control F (physical r) d c C δ (min c (edgeMin r.α) / 2) (2 + 6*b) := by
  have hm := mult_norm F r h hC
  refine ⟨h,half_pos (lt_min h.hc (edgeMin_pos r.hα r.h1)),by positivity,
    projected_lower F r h, ?_, hm, ?_, ?_⟩
  · exact (K_residual F r ha hb hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ (by positivity)) (θ_pos _).le)
  · have hle : K F (physical r) ≤ mult F (U F (physical r)) :=
      sub_le_self _ (signed_nonneg F r _ (Or.inr rfl))
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (K_nonneg F _ h)).trans hm
  · intro f
    have hh := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (signed_nonneg F r _ (Or.inl rfl))).re_inner_nonneg_right f
    change (⟪f, mult F (U F (physical r)) f - T F (physical r) 1 f⟫_ℂ).re ≤ _
    rw [inner_sub_right, Complex.sub_re]
    refine (sub_le_self _ hh).trans ((re_inner_le_norm (𝕜 := ℂ) f _).trans ?_)
    rw [sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mult F _).le_of_opNorm_le hm f) (norm_nonneg _)

end PhysicalControl

variable {F : Front} {P : Data} {d c C δ k L : ℝ}
variable (h : Control F P d c C δ k L)
include h

lemma Control.cut_bound (f : H F) : k * (1+P.B) * ‖cut (profile F) f‖ ^ 2 ≤
    form (K F P) f := by
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (θ_pos _).le (sq_nonneg _))) h.hk.le) (h.projected f)

lemma Control.gap : Gap (K F P) (innerSL ℂ (profile F)) (k * (1+P.B)) := by
  intro f hf
  change ⟪profile F, f⟫_ℂ = 0 at hf
  simpa [cut_apply,hf] using h.cut_bound f

theorem Control.inverse_profile :
    ∃ f, K F P f = profile F ∧ ‖f‖ ≤ 1 / (k * θ P) ∧
      ‖cut (profile F) f‖ ≤ (1 / k ^ 2) * (L * δ) / (1 + P.B) := by
  refine K_inverse_profile F _ _ h.hk P.hB (θ_pos P) (fun f => ?_) h.smallK
  rw [form_cut]
  exact h.projected f

lemma Control.smallD :
    ‖cut (profile F) (D F P (profile F))‖ ≤ 2 * δ * (1 + P.B) := by
  refine rankOne_residual (unit F) (a := (U F P).value 1) P.hB ?_ (T_bound F P h.bounds)
  simpa only [unit, mul_one] using mult_oscillation F _ (U_oscillation F _ h.bounds) (profile F)

lemma Control.compressedD : ‖cut (profile F) ∘L D F P ∘L cut (profile F)‖ ≤
    (C+1)*(1+P.B) := by
  have hd : δ ≤ 1 := by linarith only [h.bounds.small, h.bounds.dc]
  refine (compressed_norm (U := mult F (U F P)) (unit F) (T_bound F P h.bounds)).trans ?_
  linarith only [h.multNorm,hd,P.hB]

omit h

/-- Constants in front of the small thickness error for the ξ and η
remainders. The last two are obtained from different mode equations. -/
def X (d c C k L : ℝ) := max (2 / (3*d)) (L*C / (c*k))
def Y (d c C k L : ℝ) := (X d c C k L * √C + (1 / √c) * L) / k
def Z (d c C k L : ℝ) := (2 * √C + (C+1) * X d c C k L * √C) / c

def threshold (d c C k L : ℝ) :=
  min d (min (1 / X d c C k L) (1 / (2 * X d c C k L * √C * (1 / √c))))

lemma X_pos (hd : 0 < d) (c C k L : ℝ) : 0 < X d c C k L :=
  lt_max_of_lt_left (by positivity)

lemma threshold_pos (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (k L : ℝ) :
    0 < threshold d c C k L := by
  have := X_pos hd c C k L
  unfold threshold
  positivity

def amp (F : Front) (x : H F) := (⟪profile F,x⟫_ℂ).re

lemma real_inner {x : H F} (hx : IsReal F x) :
    ⟪profile F,x⟫_ℂ = (amp F x : ℂ) := by
  have hs : star x = x := by
    apply Lp.ext
    filter_upwards [star_ae F x, hx] with z hz hi
    rw [hz]
    exact Complex.ext (by simp) (by simp [hi])
  have he := star_inner F (profile F) x
  rw [profile_real, hs] at he
  have him := congrArg Complex.im he
  rw [Complex.conj_im] at him
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

lemma amplitude_bound (F : Front) (x : H F) :
    ‖⟪profile F,x⟫_ℂ‖ ≤ ‖x‖ := by
  simpa only [unit, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (profile F) x

variable {τ : ℝ} {p : H F × H F}
include h

theorem Control.transverse (ht : 0 < τ) (hp : RealPair F P τ p) :
    ‖cut (profile F) p.1‖ ≤ X d c C k L * δ * ‖⟪profile F,p.1⟫_ℂ‖ := by
  have hd := h.bounds.hd
  have hc := h.bounds.hc
  have hk := h.hk
  have hB := P.hB
  have hδ := F.small.1.trans_le h.bounds.thin
  have ht' := θ_pos P
  refine mode_transverse (unit F) (K_nonneg F P h.bounds) (mul_pos hc ht')
    (WeightedBlock.K_lower F P h.bounds) (by positivity : 0 < 3*d*(1+P.B))
    (by positivity : 0 < k*(1+P.B)) (D_gap F P h.bounds) h.gap ?_ ?_
    hp.1.1 hp.1.2.1 (neg_neg_of_pos (sq_pos_of_pos ht))
  · have h₁ := (div_le_iff₀ (show 0 < 3*d by positivity)).mp
      (show 2 / (3*d) ≤ X d c C k L from le_max_left _ _)
    refine h.smallD.trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ δ * (1+P.B) by positivity)]
  · have h₂ := (div_le_iff₀ (mul_pos hc hk)).mp
      (show L*C / (c*k) ≤ X d c C k L from le_max_right _ _)
    refine (mul_le_mul h.smallK h.normK (norm_nonneg _) ((norm_nonneg _).trans h.smallK)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ δ * θ P * (1+P.B) by positivity)]

omit h

/-- Normalized estimates from (fr:spec)(iii). The factor √ϑ multiplies
the second component to avoid introducing any inverse at zero. -/
structure Sizes (F : Front) (P : Data) (p : H F × H F) (c C x δ : ℝ) : Prop where
  first : ⟪profile F,p.1⟫_ℂ = (amp F p.1 : ℂ)
  second : ⟪profile F,p.2⟫_ℂ = (amp F p.2 : ℂ)
  pos : 0 < amp F p.1
  pos' : 0 < amp F p.2
  product : 1 / 2 ≤ amp F p.1 * amp F p.2 ∧ amp F p.1 * amp F p.2 ≤ 3 / 2
  lower : √c / 2 * √(θ P) ≤ amp F p.1
  upper : amp F p.1 ≤ √C * √(θ P)
  width : amp F p.1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 * amp F p.1
  reciprocal : 1 / (2 * √C) ≤ amp F p.2 * √(θ P)
  height : amp F p.2 ≤ ‖p.2‖ ∧ ‖p.2‖ * √(θ P) ≤ 1 / √c
  residual : ‖cut (profile F) p.1‖ ≤ x * δ * amp F p.1

include h

theorem Control.sizes (he : δ ≤ threshold d c C k L)
    (ht : 0 < τ) (hp : RealPair F P τ p) : Sizes F P p c C (X d c C k L) δ := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hX := X_pos h.bounds.hd c C k L
  have hδ := F.small.1.trans_le h.bounds.thin
  have hθ := θ_pos P
  obtain ⟨_,h₁,h₂⟩ := (show δ ≤ d ∧ δ ≤ 1 / X d c C k L ∧
      δ ≤ 1 / (2 * X d c C k L * √C * (1 / √c)) by
    simpa only [threshold,le_min_iff] using he)
  rw [le_div_iff₀ hX] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  have hr := h.transverse ht hp
  obtain ⟨hA,hξ,hξ',hη,_⟩ := mode_sizes (unit F) (K_nonneg F P h.bounds)
    (WeightedBlock.K_lower F P h.bounds) hp.1.1 hp.1.2.2.1 hr
  have ha : 0 < amp F p.1 := by
    obtain ⟨a,ha,he⟩ := hp.1.2.2.2
    rwa [amp, he, Complex.ofReal_re]
  have heq := real_inner hp.2.1
  have heq' := real_inner hp.2.2
  have hnorm : ‖⟪profile F,p.1⟫_ℂ‖ = amp F p.1 := by
    rw [heq, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [hnorm] at hA hξ' hr
  have hu : amp F p.1 ≤ √C * √(θ P) := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.le_sqrt_of_sq_le (hA.trans (K_small F P h.bounds))
  have hξ₂ : ‖p.1‖ ≤ 2 * amp F p.1 :=
    hξ'.trans (mul_le_mul_of_nonneg_right (by linarith only [h₁]) ha.le)
  have hlo : √c / 2 * √(θ P) ≤ amp F p.1 := by
    have hl := Real.sqrt_le_sqrt hξ
    rw [Real.sqrt_mul hc.le,Real.sqrt_sq (norm_nonneg _)] at hl
    linarith only [hl,hξ₂]
  have htop : ‖p.2‖ * √(θ P) ≤ 1 / √c := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hc)]
    have hu' := Real.sqrt_le_sqrt hη
    rw [Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_mul hc.le,
      Real.sqrt_sq (norm_nonneg _)] at hu'
    linarith only [hu']
  have hsmall : ‖cut (profile F) p.1‖ * ‖cut (profile F) p.2‖ ≤ 1 / 2 := by
    refine (mul_le_mul (hr.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
      (cut_contracts (unit F) p.2) (norm_nonneg _) (by positivity)).trans ?_
    linarith only [h₂, mul_le_mul_of_nonneg_left htop
      (show 0 ≤ X d c C k L * δ * √C by positivity)]
  obtain ⟨hb,hb₁,hb₂⟩ := second_coefficient (unit F) hp.1.2.2.1 ha heq heq' hsmall
  refine ⟨heq,heq',ha,hb,⟨hb₁,hb₂⟩,hlo,hu,⟨hnorm ▸ amplitude_bound F _,hξ₂⟩,
    ?_,⟨?_,htop⟩,hr⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hb₁,mul_le_mul_of_nonneg_right hu hb.le]
  · simpa only [heq', Complex.norm_real,Real.norm_of_nonneg hb.le] using amplitude_bound F p.2

/-- The K equation controls the η remainder at the ordinary scale.
The D equation gives the second estimate, crucial when |m| is large. -/
theorem Control.eta_two (hp : RealPair F P τ p) (hs : Sizes F P p c C (X d c C k L) δ)
    (hm : m F P < 0) (hτ : c * |m F P| * θ P ≤ τ ^ 2) :
    ‖cut (profile F) p.2‖ ≤ Y d c C k L * δ * (√(θ P) / (1 + P.B)) ∧
    ‖cut (profile F) p.2‖ ≤ Z d c C k L * δ * ((1 + P.B) / (|m F P| * √(θ P))) := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hk := h.hk
  have hL := h.hL
  have hX := X_pos h.bounds.hd c C k L
  have hδ := F.small.1.trans_le h.bounds.thin
  have hθ := θ_pos P
  have hB := P.hB
  obtain ⟨h₁,h₂⟩ := mode_eta_bounds (unit F) h.gap hp.1.1 hp.1.2.1
  rw [abs_neg,abs_of_nonneg (sq_nonneg _),hs.first,Complex.norm_real,
    Real.norm_of_nonneg hs.pos.le] at h₂
  have hξ := hs.residual.trans (mul_le_mul_of_nonneg_left hs.upper (by positivity))
  constructor
  · have hη := mul_le_mul (amplitude_bound F p.2) h.smallK (norm_nonneg _) (norm_nonneg _)
    have he := mul_le_mul_of_nonneg_left hs.height.2 (show 0 ≤ L * δ * √(θ P) by positivity)
    have hid : ‖p.2‖ * (L * δ * θ P) = L * δ * √(θ P) * (‖p.2‖ * √(θ P)) := by
      rw [mul_mul_mul_comm (L*δ), Real.mul_self_sqrt hθ.le]
      ring
    rw [hid] at hη
    rw [Y, ← mul_div_assoc, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith only [h₁, hξ, hη.trans he]
  · have hD := mul_le_mul hs.upper h.smallD (norm_nonneg _) (by positivity)
    have hD' := mul_le_mul h.compressedD hξ (norm_nonneg _) (by positivity)
    have h₃ := (mul_le_mul_of_nonneg_right hτ (norm_nonneg _)).trans h₂
    have h₄ := h₃.trans (add_le_add hD hD')
    have hpos := abs_pos.mpr hm.ne
    rw [Z, ← mul_div_assoc, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_mul_eq_mul_div, le_div_iff₀ hc]
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hθ)).mp
    rw [show ‖cut (profile F) p.2‖ * (|m F P| * √(θ P)) * c * √(θ P) =
        c * |m F P| * θ P * ‖cut (profile F) p.2‖ by
      rw [mul_right_comm _ c, mul_assoc _ (|m F P| * √(θ P)), mul_assoc |m F P|,
        Real.mul_self_sqrt hθ.le]
      ring]
    linarith only [h₄]

theorem Control.eta_min (hp : RealPair F P τ p) (hs : Sizes F P p c C (X d c C k L) δ)
    (hm : m F P < 0) (hτ : c * |m F P| * θ P ≤ τ ^ 2) :
    ‖cut (profile F) p.2‖ ≤ max (Y d c C k L) (Z d c C k L) * δ *
      min (√(θ P) / (1 + P.B)) ((1 + P.B) / (|m F P| * √(θ P))) := by
  have hδ := F.small.1.trans_le h.bounds.thin
  have hB := P.hB
  obtain ⟨h₁,h₂⟩ := h.eta_two hp hs hm hτ
  rcases le_total (√(θ P) / (1 + P.B)) ((1 + P.B) / (|m F P| * √(θ P))) with hle | hle
  · rw [min_eq_left hle]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le) (by positivity))
  · rw [min_eq_right hle]
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) (by positivity))

omit h

def compLower (d c C k : ℝ) := min (3*d / (1 + 1 / √c * (2 * √C)) ^ 2) (k / 9)

lemma compLower_pos (hd : 0 < d) (hk : 0 < k) (c C : ℝ) :
    0 < compLower d c C k := by
  unfold compLower
  positivity

/-- The oblique decomposition gives a uniform positive energy on both
complements. These bounds are stated on the complex Hilbert space. -/
structure Complement (F : Front) (P : Data) (p : H F × H F) (lo hi : ℝ) : Prop where
  dForm : ∀ e, ⟪p.2,e⟫_ℂ = 0 →
    lo * (1 + P.B) * ‖e‖ ^ 2 ≤ form (D F P) e ∧ form (D F P) e ≤ hi * (1 + P.B) * ‖e‖ ^ 2
  kForm : ∀ f, ⟪p.1,f⟫_ℂ = 0 →
    lo * (1 + P.B) * ‖f‖ ^ 2 ≤ form (K F P) f ∧ form (K F P) f ≤ hi * (1 + P.B) * ‖f‖ ^ 2

include h

theorem Control.complement (hp : RealPair F P τ p) (hs : Sizes F P p c C (X d c C k L) δ) :
    Complement F P p (compLower d c C k) C := by
  have hd := h.bounds.hd
  have hk := h.hk
  have hB := P.hB
  have h₀ : ⟪profile F,p.1⟫_ℂ ≠ 0 := by rw [hs.first]; exact_mod_cast hs.pos.ne'
  have hD := (D_gap F P h.bounds).mode_perp (D_symm F P) (by positivity)
    h₀ hp.1.2.2.1 (neg_nonpos.mpr (sq_nonneg τ)) hp.1.2.1
  have hK := projected_mode_perp (unit F) h₀ (by positivity : 0 ≤ k*(1+P.B)) h.cut_bound
  have hnorm : ‖p.2‖ * ‖p.1‖ ≤ 1 / √c * (2 * √C) := by
    have hξ := hs.width.2.trans (mul_le_mul_of_nonneg_left hs.upper (by norm_num))
    refine (mul_le_mul_of_nonneg_left hξ (norm_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hs.height.2 (show 0 ≤ 2 * √C by positivity)]
  have hr : ‖p.1‖ / ‖⟪profile F,p.1⟫_ℂ‖ ≤ 2 := by
    rw [hs.first, Complex.norm_real, Real.norm_of_nonneg hs.pos.le, div_le_iff₀ hs.pos]
    exact hs.width.2
  constructor
  · intro e he
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hD e he), h.upperD e⟩
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hnorm) _)
  · intro f hf
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hK f hf), ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc
        _ ≤ ((1:ℝ)+2)^2 := pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hr) _
        _ = 9 := by norm_num
    · refine (re_inner_le_norm (𝕜 := ℂ) f (K F P f)).trans ?_
      rw [sq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((K F P).le_of_opNorm_le h.normK f) (norm_nonneg _)

omit h

/-- The mode estimates in the variables of the paper, with the implicit
constants made explicit. The mode is always the same normalized real pair. -/
structure Estimates (F : Front) (P : Data) (p : H F × H F) (d c C δ k L : ℝ) : Prop where
  sizes : Sizes F P p c C (X d c C k L) δ
  remainder : ‖cut (profile F) p.2‖ ≤ max (Y d c C k L) (Z d c C k L) * δ *
      min (√(θ P) / (1 + P.B)) ((1 + P.B) / (|m F P| * √(θ P)))
  complementary : Complement F P p (compLower d c C k) C

include h in
theorem Control.estimates (he : δ ≤ threshold d c C k L)
    (hm : m F P < 0) (ht : Unstable F P d c C τ) (hp : RealPair F P τ p) :
    Estimates F P p d c C δ k L := by
  have hs := h.sizes he ht.positive hp
  exact ⟨hs,h.eta_min hp hs hm ht.lower,h.complement hp hs⟩

/-- All constants are chosen before any front, frequency or shear. -/
theorem uniform_control {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∃ c C k L : ℝ, 0 < c ∧ 0 < C ∧ 0 < k ∧ 0 < L ∧
      ∀ F : Front, error α F.ε ≤ d₀ α → ∀ r : Regime, r.α = α →
        Control F (physical r) (d₀ α) c C (error α F.ε) k L := by
  obtain ⟨a,b,ha,hb,hR⟩ := FrozenKernel.R_bounds hα h1
  have hc : 0 < c₀ a := lt_min (by norm_num) (by positivity)
  have hC : 0 < C₀ α b := lt_of_lt_of_le (by norm_num : (0:ℝ) < 5/4) (le_max_left _ _)
  refine ⟨c₀ a, C₀ α b, min (c₀ a) (edgeMin α) / 2, 2 + 6*b,
    hc, hC, half_pos (lt_min hc (edgeMin_pos hα h1)), by positivity, ?_⟩
  intro F he r hr
  subst α
  have hg := physical_bounds F r ha hb
    ((FrozenKernel.R_C1 r.hα r.h1 r.hk).differentiable one_ne_zero) hR he
  exact physical_control F r hg ha hb hR
    ((le_max_left _ _).trans (le_max_right _ _)) le_rfl

/-- The coefficient estimates require only a further choice of the same
thickness, uniform over the whole range of parameters at fixed α. -/
theorem choose_thickness {α z : ℝ} (h1 : α < 1) (hz : 0 < z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ y ∈ Ioc (0 : ℝ) ε, error α y ≤ z := by
  have hc : Continuous (error α) := continuous_id.add
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr h1.le))))
  have h0 : error α 0 = 0 := by simp [error, Real.zero_rpow (sub_pos.mpr h1).ne']
  have hm := hc.continuousAt (x := 0) (gt_mem_nhds (show error α 0 < z by rw [h0]; exact hz))
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨min (1/4) (η/2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro y hy
  have hi : y ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hy.1.le]
    linarith [hy.2.trans (min_le_right _ _)]
  exact (show error α y < z from hη' hi).le

/-- Lemma 2.5 for the physical kernel, including both parts of (iii) and
the complex energy estimates of (iv). Here negativity of m specifies the
unstable region. No estimates on operators or on modes are assumed. -/
theorem physical_modes {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∃ c C k L ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < k ∧ 0 < L ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      0 < compLower (d₀ α) c C k ∧
      ∀ F : Front, F.ε ≤ ε → ∀ r : Regime, r.α = α →
        Control F (physical r) (d₀ α) c C (error α F.ε) k L ∧
        (m F (physical r) < 0 → ∃ τ, Unstable F (physical r) (d₀ α) c C τ ∧
          ∀ p, RealPair F (physical r) τ p →
            Estimates F (physical r) p (d₀ α) c C (error α F.ε) k L) := by
  obtain ⟨c,C,k,L,hc,hC,hk,hL,hu⟩ := uniform_control hα h1
  have hd := d₀_pos hα h1
  obtain ⟨ε,hε,hε',he⟩ := choose_thickness h1 (threshold_pos hd hc hC k L)
  refine ⟨c,C,k,L,ε,hc,hC,hk,hL,hε,hε',compLower_pos hd hk c C,?_⟩
  intro F hf r hr
  have he' := he F.ε ⟨F.small.1,hf⟩
  have hb := hu F (he'.trans (min_le_left _ _)) r hr
  refine ⟨hb,fun hm => ?_⟩
  obtain ⟨τ,ht⟩ := spectrum_of_negative F _ hb.bounds hm
  exact ⟨τ,ht,fun _ hp => hb.estimates he' hm ht hp⟩

/-- Relation to δ₀ in the constants convention of §2.1. -/
theorem error_bound {α : ℝ} (hα : 0 < α) (F : Front) :
    error α F.ε ≤ (1 + 2 * FrozenKernel.C α) * F.ε ^ (1-α) := by
  have h := Real.rpow_le_rpow_of_exponent_ge F.small.1
    (by linarith [F.small.2]) (show 1-α ≤ 1 by linarith)
  rw [Real.rpow_one] at h
  rw [error, add_mul, one_mul]
  exact add_le_add h le_rfl

/-- The energy norm of either complex eigenmode in (fr:nnorm) is a
Hilbert product norm, independently of the product used for the spectrum. -/
def eigenmode (F : Front) (p : H F × H F) (τ : ℝ) (z : ℂ) : Pair F :=
  WithLp.toLp 2 (p.1, (z * (τ : ℂ)) • p.2)

theorem eigenmode_sq {z : ℂ} (hz : ‖z‖ = 1) :
    ‖eigenmode F p τ z‖ ^ 2 = ‖p.1‖ ^ 2 + τ ^ 2 * ‖p.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖p.1‖ ^ 2 + ‖(z * (τ : ℂ)) • p.2‖ ^ 2 = _
  rw [norm_smul, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

include h in
theorem Control.eigenmode_bounds (ht : Unstable F P d c C τ) (hp : RealPair F P τ p)
    (hs : Sizes F P p c C (X d c C k L) δ) {z : ℂ} (hz : ‖z‖ = 1) :
    min c (c / (4*C)) * (θ P + |m F P|) ≤ ‖eigenmode F p τ z‖ ^ 2 ∧
    ‖eigenmode F p τ z‖ ^ 2 ≤ max (4*C) (2*C / c) * (θ P + |m F P|) := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hθ := θ_pos P
  have hr := hs.residual
  rw [show amp F p.1 = ‖⟪profile F,p.1⟫_ℂ‖ by
    rw [hs.first, Complex.norm_real, Real.norm_of_nonneg hs.pos.le]] at hr
  obtain ⟨_,hx,_,hy,hn⟩ := mode_sizes (unit F) (K_nonneg F P h.bounds)
    (WeightedBlock.K_lower F P h.bounds) hp.1.1 hp.1.2.2.1 hr
  have hx' : ‖p.1‖ ^ 2 ≤ 4*C * θ P := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hs.width.2.trans
      (mul_le_mul_of_nonneg_left hs.upper (by norm_num))) 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hC.le,Real.sq_sqrt hθ.le] at hh
    linarith only [hh]
  have hy' : 1 ≤ 4*C * θ P * ‖p.2‖ ^ 2 := by
    have hn' := pow_le_pow_left₀ zero_le_one hn 2
    rw [one_pow,mul_pow] at hn'
    exact hn'.trans (mul_le_mul_of_nonneg_right hx' (sq_nonneg _))
  have lo : c / (4*C) * |m F P| ≤ τ ^ 2 * ‖p.2‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht.lower (sq_nonneg _))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hy' (show 0 ≤ c * |m F P| by positivity)]
  have hi : τ ^ 2 * ‖p.2‖ ^ 2 ≤ 2*C / c * |m F P| := by
    refine (mul_le_mul_of_nonneg_right ht.upper (sq_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*C * |m F P| by positivity)]
  rw [eigenmode_sq hz,mul_add,mul_add]
  constructor
  · exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) hθ.le).trans hx)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans lo)
  · exact add_le_add (hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ.le))
      (hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

end Gsqg.ModeScale
