module

public import Gsqg.ModeScale

@[expose] public section

/-!
# Physical Dirichlet form and inverse comparison

Lemmas (fr:elem) and (fr:K). Translate the division-free edge form back
to the paper's φg convention, identifying the full complex inner product.
Both signs of the projected operator, the drift, and the smaller γ
oscillation are bounded with a common constant times ε^(1−α).
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.Coercivity

namespace Gsqg.FrozenDirichlet

variable (F : Front) (r : Regime)

/-- Density of the first integral of (fr:K)(i) on E₊². -/
def interaction (g : ℝ → ℂ) (z : ℝ × ℝ) : ℝ :=
  p F z.1 * p F z.2 * M (physical r).G (-1) z.1 z.2 * ‖g z.1 - g z.2‖ ^ 2

theorem interaction_ae (f : H F) (g : ℝ → ℂ) (hfg : ⇑f =ᵐ[μ F] mulProfile F g) :
    interaction F r g =ᵐ[(μ F).prod (μ F)] edge F (kernel F (physical r).G (-1)) f := by
  have hh := hfg.and (ae_pos F)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
    Measure.quasiMeasurePreserving_snd.ae hh] with z hx hy
  change f z.1 = mulProfile F g z.1 ∧ _ at hx
  change f z.2 = mulProfile F g z.2 ∧ _ at hy
  have he : (F.φ z.2 : ℂ) * f z.1 - (F.φ z.1 : ℂ) * f z.2 =
      (F.φ z.1 : ℂ) * (F.φ z.2 : ℂ) * (g z.1 - g z.2) := by
    rw [hx.1, hy.1, mulProfile, mulProfile]
    ring
  simp only [interaction, edge, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.2.2.le,
    Real.norm_of_nonneg hy.2.2.le, p, Real.sign_of_pos hx.2.1, Real.sign_of_pos hy.2.1,
    kernel, Complex.ofReal_re]
  ring

theorem dirichlet_identity (f : H F) (g : ℝ → ℂ) (hfg : ⇑f =ᵐ[μ F] mulProfile F g) :
    Integrable (interaction F r g) ((μ F).prod (μ F)) ∧
    Integrable (fun x => gamma F (U F (physical r)) (kernel F (physical r).G (-1)) x *
      ‖f x‖ ^ 2) (μ F) ∧
    ⟪f, K F (physical r) f⟫_ℂ =
      (((∫ z, interaction F r g z ∂(μ F).prod (μ F)) / 2 +
        ∫ x, gamma F (U F (physical r)) (kernel F (physical r).G (-1)) x * ‖f x‖ ^ 2
          ∂μ F : ℝ) : ℂ) := by
  have hs := kernel_symmetric F (physical r).G (-1)
  have he := interaction_ae F r f g hfg
  refine ⟨(edge_integrable F _ hs f).congr he.symm, gamma_integrable F _ _ f, ?_⟩
  rw [integral_congr_ae he, ← dirichlet F _ _ hs]
  exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (K_sa F (physical r))).coe_re_inner_self_apply f).symm

/-- Every L² vector has such a quotient as a weighted class. Values at
the endpoints are entirely irrelevant for this representation. -/
theorem quotient (f : H F) :
    ∃ g : ℝ → ℂ, Measurable g ∧ ⇑f =ᵐ[μ F] mulProfile F g ∧
      Integrable (fun x => p F x * ‖g x‖ ^ 2) (μ F) := by
  let g (x : ℝ) := f x / (F.φ x : ℂ)
  have he : ⇑f =ᵐ[μ F] mulProfile F g := by
    filter_upwards [ae_pos F] with x hx
    rw [mulProfile, show g x = _ from rfl, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.2.ne')]
  refine ⟨g, (Lp.stronglyMeasurable f).measurable.div
    (Complex.continuous_ofReal.measurable.comp F.smooth.continuous.measurable), he, ?_⟩
  apply (sq_integrable F f).congr
  filter_upwards [ae_pos F, he] with x hx he
  rw [he, mulProfile, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hx.2.le,
    p, Real.sign_of_pos hx.1, one_mul]

theorem minus_pos {x y : ℝ} (hx : x ∈ plus F) (hy : y ∈ plus F) :
    0 < M (physical r).G (-1) x y := by
  obtain ⟨ha,hb,_⟩ := separation F hx hy
  change 0 < M (physicalKernel r r.hk.le) (-1) x y
  rw [minus_eq, sub_pos]
  exact FrozenKernel.G_strictAntiOn r.hα r.h1 r.hk.le (mem_Ici.mpr (abs_nonneg _))
    (mem_Ici.mpr (by linarith)) (by linarith)

theorem cut_both (s : ℝ) (hs : |s| ≤ 1) :
    ‖cut (profile F) ∘L T F (physical r) s‖ ≤ error r.α F.ε := by
  refine cut_operator_le F _ (F.small.1.le.trans (thin_error F r)) ?_
  intro x hx y _
  simp only [kernel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact oscillation F r r.hk.le hs hx y

variable {d c C δ : ℝ}

theorem inverse_domination (h : Bounds F (physical r) d c C δ)
    (f : H F) (hf : Nonnegative F f) :
    let v := Ring.inverse (K F (physical r)) f
    K F (physical r) v = f ∧ Nonnegative F v ∧
      ∀ᵐ x ∂μ F, 0 ≤ (f x).re / (U F (physical r)).value x ∧
        (f x).re / (U F (physical r)).value x ≤ (v x).re := by
  have hp (x : ℝ) (hx : x ∈ plus F) : 0 < (U F (physical r)).value x := by
    have := h.hd
    have := r.hB
    exact (show 0 < 4*d*(1+r.B) by positivity).trans_le (U_lower F _ h x hx)
  obtain ⟨v,hv,_⟩ := K_inverse_domination F (U F (physical r)) _
    (kernel_symmetric F (physical r).G (-1)) h.nonnegative hp
    (mul_pos h.hc (θ_pos _)) (WeightedBlock.K_lower F _ h) hf
  have he : Ring.inverse (K F (physical r)) f = v := by
    have heq : K F (physical r) v = f := hv.1
    rw [← heq]
    exact congrArg (fun A : H F →L[ℂ] H F => A v)
      (Ring.inverse_mul_cancel _ (K_unit F _ h))
  dsimp only
  rw [he]
  exact hv

/-- Simultaneous estimates with the same δ₀ on both signed kernels, U,
γ, and the projected vectors. The constants c and k need not coincide. -/
structure Estimates (d c C k δ : ℝ) : Prop where
  bounds : Bounds F (physical r) d c C (error r.α F.ε)
  comparison : ∀ x ∈ plus F, ∀ y ∈ plus F,
    0 < M (physical r).G (-1) x y ∧ M (physical r).G (-1) x y ≤ M (physical r).G₀ (-1) x y ∧
      M (physical r).G₀ (-1) x y ≤ C
  low_edge : r.κ ≤ 1 → ∀ x ∈ plus F, ∀ y ∈ plus F,
    ModeScale.edgeMin r.α ≤ M (physical r).G (-1) x y
  drift : ∀ x ∈ plus F, 4*d*(1+r.B) ≤ (U F (physical r)).value x ∧
    (U F (physical r)).value x ≤ C*(1+r.B) ∧
    |(U F (physical r)).value x - (U F (physical r)).value 1| ≤ δ*(1+r.B)
  oscillation : ∀ s, |s| ≤ 1 → ∀ x ∈ plus F, ∀ y,
    |M (physical r).G s x y - M (physical r).G s 1 y| ≤ δ
  projected : ∀ s, |s| ≤ 1 → ‖cut (profile F) ∘L T F (physical r) s‖ ≤ δ
  gamma_estimate : ∀ x ∈ plus F,
    let γ := gamma F (U F (physical r)) (kernel F (physical r).G (-1))
    c * θ (physical r) ≤ γ x ∧ γ x ≤ C * θ (physical r) ∧
      |γ x - γ 1| ≤ δ * θ (physical r)
  coercivity : ∀ f : H F,
    k * ((1+r.B) * ‖cut (profile F) f‖ ^ 2 + θ (physical r) * ‖f‖ ^ 2) ≤
      form (K F (physical r)) f ∧
    form (K F (physical r)) f ≤ C * (1+r.B) * ‖f‖ ^ 2
  profile_form : c * θ (physical r) ≤ form (K F (physical r)) (profile F) ∧
    form (K F (physical r)) (profile F) ≤ C * θ (physical r)
  residual : ‖cut (profile F) (K F (physical r) (profile F))‖ ≤ δ * θ (physical r)
  inverse_residual : ‖cut (profile F) (Ring.inverse (K F (physical r)) (profile F))‖ ≤
    (1/k^2) * δ / (1+r.B)
  positive_inverse : ∀ f : H F, Nonnegative F f →
    let v := Ring.inverse (K F (physical r)) f
    K F (physical r) v = f ∧ Nonnegative F v ∧
      ∀ᵐ x ∂μ F, 0 ≤ (f x).re / (U F (physical r)).value x ∧
        (f x).re / (U F (physical r)).value x ≤ (v x).re

theorem assemble {k L : ℝ} (h : ModeScale.Control F (physical r) d c C (error r.α F.ε) k L)
    (hC : D₀ r.α ≤ C) (hδ : error r.α F.ε ≤ δ) (hL : L * error r.α F.ε ≤ δ)
    (hγ : ∀ x ∈ plus F,
      let γ := gamma F (U F (physical r)) (kernel F (physical r).G (-1))
      |γ x - γ 1| ≤ δ * θ (physical r)) :
    Estimates F r d c C k δ := by
  refine ⟨h.bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inverse_domination F r h.bounds⟩
  · intro x hx y hy
    exact ⟨minus_pos F r hx hy, (minus_bounds F r r.hk.le hx hy).2,
      (base_bounds F r hx hy).2.trans hC⟩
  · exact fun hk _ hx _ hy => ModeScale.edge_lower F r hk hx hy
  · intro x hx
    refine ⟨U_lower F _ h.bounds x hx, (FrozenProjection.U_upper F r hx).2.trans ?_,
      (U_oscillation F _ h.bounds x hx).trans
        (mul_le_mul_of_nonneg_right hδ (by linarith [(physical r).hB]))⟩
    linarith [mul_le_mul_of_nonneg_right h.bounds.hC r.hB]
  · intro s hs x hx y
    exact (oscillation F r r.hk.le hs hx y).trans hδ
  · exact fun s hs => (cut_both F r s hs).trans hδ
  · intro x hx
    have hg := gamma_bounds F _ h.bounds x hx
    exact ⟨hg.1,hg.2,hγ x hx⟩
  · intro f
    refine ⟨h.projected f, (re_inner_le_norm (𝕜 := ℂ) f (K F (physical r) f)).trans ?_⟩
    rw [sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((K F _).le_of_opNorm_le h.normK f) (norm_nonneg _)
  · exact K_profile_bounds F _ _ (kernel_symmetric F _ _) (gamma_bounds F _ h.bounds)
  · exact h.smallK.trans (mul_le_mul_of_nonneg_right hL (θ_pos _).le)
  · obtain ⟨f,hf,_,he⟩ := h.inverse_profile
    have hi : Ring.inverse (K F (physical r)) (profile F) = f := by
      rw [← hf]
      exact congrArg (fun A : H F →L[ℂ] H F => A f)
        (Ring.inverse_mul_cancel _ (K_unit F _ h.bounds))
    rw [hi]
    exact he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by positivity)) (by linarith [(physical r).hB]))

theorem error_power : error r.α F.ε ≤ (1 + 2*FrozenKernel.C r.α) * F.ε ^ (1-r.α) := by
  have he := Real.self_le_rpow_of_le_one F.small.1.le (by linarith [F.small.2])
    (show 1-r.α ≤ 1 by linarith [r.hα])
  unfold error
  linarith

/-- All constants precede the choices of profile, shear, and frequency.
The common δ₀ is exactly a constant times ε^(1−α), as in §2.1. -/
theorem uniform_estimates {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ c C k L : ℝ, 0 < c ∧ 0 < C ∧ 0 < k ∧ 0 < L ∧
      ∀ F : Front, L * F.ε ^ (1-α) ≤ d₀ α →
      ∀ r : Regime, r.α = α → Estimates F r (d₀ α) c C k (L * F.ε ^ (1-α)) := by
  obtain ⟨a,b,ha',hb,hR⟩ := FrozenKernel.R_bounds ha h1
  have hc : 0 < c₀ a := lt_min (by norm_num) (by positivity)
  have hC : 0 < C₀ α b := lt_of_lt_of_le (by norm_num : (0:ℝ) < 5/4) (le_max_left _ _)
  have hh := FrozenKernel.C_pos ha h1
  refine ⟨c₀ a, C₀ α b, min (c₀ a) (ModeScale.edgeMin α) / 2,
    (2 + 6*b) * (1 + 2*FrozenKernel.C α), hc, hC,
    half_pos (lt_min hc (ModeScale.edgeMin_pos ha h1)), by positivity, ?_⟩
  intro F he r hr
  subst α
  let δ := (2 + 6*b) * (1 + 2*FrozenKernel.C r.α) * F.ε ^ (1-r.α)
  have hL : (2+6*b) * error r.α F.ε ≤ δ := by
    unfold δ
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (error_power F r) (by positivity)
  have hδ : error r.α F.ε ≤ δ :=
    (le_mul_of_one_le_left (F.small.1.le.trans (thin_error F r)) (by linarith : 1 ≤ 2+6*b)).trans hL
  have hD : D₀ r.α ≤ C₀ r.α b := (le_max_left _ _).trans (le_max_right _ _)
  have hg := physical_bounds F r ha' hb
    ((FrozenKernel.R_C1 r.hα r.h1 r.hk).differentiable one_ne_zero) hR (hδ.trans he)
  have h := ModeScale.physical_control F r hg ha' hb hR hD le_rfl
  refine assemble F r h hD hδ hL ?_
  intro x hx
  exact (ModeScale.gamma_oscillation F r ha' hb hR x hx).trans
    (mul_le_mul_of_nonneg_right hL (θ_pos _).le)

/-- The same smallness threshold works for the whole family of regimes. -/
theorem common_thickness {α L : ℝ} (h1 : α < 1) (ha : 0 < α) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/4 ∧ ∀ ε ∈ Ioc (0 : ℝ) a, L * ε ^ (1-α) ≤ d₀ α := by
  have hd := div_pos (d₀_pos ha h1) hL
  refine ⟨min (1/4) ((d₀ α / L) ^ (1-α)⁻¹),
    lt_min (by norm_num) (Real.rpow_pos_of_pos hd _), min_le_left _ _, ?_⟩
  intro ε hε
  have he := Real.rpow_le_rpow hε.1.le (hε.2.trans (min_le_right _ _)) (sub_nonneg.mpr h1.le)
  rw [Real.rpow_inv_rpow hd.le (sub_pos.mpr h1).ne'] at he
  rw [mul_comm]
  exact (le_div_iff₀ hL).mp he

end Gsqg.FrozenDirichlet
