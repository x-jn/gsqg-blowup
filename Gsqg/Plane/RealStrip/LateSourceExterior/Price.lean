module

public import Gsqg.LateSourceExterior

@[expose] public section

/-!
# Exterior estimates with separate costs on the two closed time intervals

At the joining point the late weight is at most twice the early weight.
The early control therefore needs no factor of ε⁻¹ᐟ². We recover the
two controls from exactly the same clipped representative. Only the
output is projected away from the zero frequency.
-/
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.LateSourceExterior

open Weighted (Front)
open Mixed (mixed)
open LateSpace (Params)
open LateSourceAggregate (Price price_regular)
open LateSourceScale (Realizes)
open LateSourcePhysical (read represents exterior)
open StripTimes (q epsilon nextScale)
open StripLinearLow (tiny weight)
open SourceCutoff (tiny_pos)
open SourceCutoffPrice (Matching)
open ModeLeibniz (profile)
open StripSourceAverage (Majorant total M M_total)
open StripSourceResidual (charge charge_nonneg charge_mass clip_bound output Solution
  smooth clean_late density R total_R base base_pos rough_ratio)
open StripSourceSix (LateData count width smooth_small bandwidth_small)

set_option maxRecDepth 6000
set_option maxHeartbeats 850000

variable {F : Front} {p : Params} {α C c₀ c₁ lo m l f A B : ℝ}
    {lam : ℝ → ℝ} {G : Majorant} {P : Icc p.a 0 → ℝ → profile F.ε → ℂ}
    {U V : LateSourceScale.Field F p}

/-- A single physical source with no loss on the early interval. -/
def WindowPrice (p : Params) (lam : ℝ → ℝ) (U : LateSourceScale.Field F p) (A : ℝ) : Prop :=
  ∃ h, Realizes p h U ∧ Price p lam h (2 * (tiny p.L)⁻¹ * A) (2 * A)

theorem WindowPrice.add (hu : WindowPrice p lam U A) (hv : WindowPrice p lam V B)
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s) :
    WindowPrice p lam (U+V) (A+B) := by
  obtain ⟨u,hu,h⟩ := hu
  obtain ⟨v,hv,g⟩ := hv
  refine ⟨u+v,hu.add hv,?_⟩
  rw [mul_add,mul_add]
  exact h.add g hl

theorem WindowPrice.raise (h : WindowPrice p lam U A) (hab : A ≤ B) :
    WindowPrice p lam U B := by
  obtain ⟨u,hu,hp⟩ := h
  have ht : 0 < tiny p.L := Real.exp_pos _
  exact ⟨u,hu,hp.raise (mul_le_mul_of_nonneg_left hab (by positivity))
    (mul_le_mul_of_nonneg_left hab (by norm_num))⟩

/-- Conversion to the source norm uses the small denominator only on J.
No scalar part of the source is needed. -/
theorem window_price (m : Matching p l f) (ha : 0 ≤ A)
    (hg : AEMeasurable G mixed) (hb : total G ≤ ENNReal.ofReal A)
    (hs : ∃ W, Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ G P W) :
    WindowPrice p lam (read (F := F) (p := p) P) (2*A) := by
  obtain ⟨W,hW⟩ := hs
  have ht := tiny_pos l
  have hc := charge_mass ha hg hb
    (show 4 / tiny (nextScale l) * A ≤ 2 * (tiny p.L)⁻¹ * (2*A) by
      rw [m.L,div_eq_mul_inv]; exact le_of_eq (by ring))
  have hw := hc.scale ht.le
  rw [show tiny (nextScale l) * (2 * (tiny p.L)⁻¹ * (2*A)) = 2 * (2*A) by
    rw [m.L]; field_simp] at hw
  refine ⟨_,represents hW,price_regular ?_ hc hc hc hw⟩
  filter_upwards with k
  intro _
  rw [m.Q,m.L]
  obtain ⟨r,j⟩ := hW.raw k
  refine ⟨⟨r.late,hw.pos k,r.measurable,r.scalar,?_,r.last,r.jets⟩,j⟩
  intro t h
  simp only [Pi.zero_apply,norm_zero,mul_zero,add_zero,exterior,output,LinearIsometryEquiv.norm_map]
  have hb' := clip_bound (ρ := p.ρ t) (p.w.omega.le.trans (p.w.low t)) G l k (W t)
  refine le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
    (by norm_num : (1:ℝ) ≤ 2)) (Real.exp_pos _).le) (hb'.trans ?_)
  calc
    _ ≤ tiny (nextScale l) * (2 * p.ω) / 2 * charge l G k := by
      have hp := p.w.high h.2
      have hp' := charge_nonneg l G k
      gcongr
    _ = _ := by ring

/-- The vertical derivative of the projected polynomial and the undifferentiated
rough potential have distinct costs. The latter pays the whole reciprocal
early weight, including the polynomial factor in its definition. -/
theorem envelopes (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc : 0 < c₁) (h₀ : c₀ ≤ c₁/16) :
    ∀ᶠ l : ℝ in atTop, ∀ (D : LateData α C c₁ lo m l)
      (hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1) (n : ℕ),
    let d := D.input hα ha hC hm hlo hΞ
    let ω := base l c₀ D.f n
    let E := (1+lo⁻¹)*epsilon l^2
    (smooth d).cost ≤ epsilon l^2 ∧
      (∫ k, density d k) / ω ≤ Real.exp (-(c₁ * nextScale l)/2) / ω ∧
      Real.exp (-(c₁ * nextScale l)/2) / ω ≤ epsilon l^2 ∧
      total (M (smooth d)) ≤ ENNReal.ofReal E ∧
      total (R d) ≤ ENNReal.ofReal (ω * E) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),smooth_small hC hα hm hlo,
    ExteriorJets.psi_small hα ha hlo hc,rough_ratio hc h₀] with l hl hs hr hg
  intro D hΞ n d ω E
  have : Nonempty (Icc D.t₀ D.T) := ⟨⟨D.t₀,left_mem_Icc.mpr D.late.rescale.start⟩⟩
  have hω : 0 < ω := base_pos hl c₀ D.f n
  have hf : lo ≤ d.f := D.floor
  have hp := hlo.trans_le hf
  have hi : 1 + d.f⁻¹ ≤ 1 + lo⁻¹ := by
    simpa only [one_div] using add_le_add (le_refl (1:ℝ)) (one_div_le_one_div_of_le hlo hf)
  have hS : (smooth d).cost ≤ epsilon l^2 := by
    rw [show (smooth d).cost = _ from clean_late D hα ha hC hm hlo hΞ]
    exact (hs D.floor).trans (half_le_self (sq_nonneg _))
  have hR : (∫ k, density d k) ≤ Real.exp (-(c₁ * nextScale l)/2) :=
    (hr D.floor D.thin D.late D.join D.θ D.rough).2
  refine ⟨hS,div_le_div_of_nonneg_right hR hω.le,
    (div_le_iff₀ hω).mpr ((hg hp n).trans_eq (mul_comm _ _)),?_,?_⟩
  · refine (M_total _).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_left hS (show 0 ≤ 1+d.f⁻¹ by positivity)).trans
      (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
  rw [total_R]
  apply ENNReal.ofReal_le_ofReal
  have hr' : (∫ k, density d k) ≤ ω*epsilon l^2 := hR.trans (hg hp n)
  unfold E
  rw [mul_left_comm ω]
  exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans
    (mul_le_mul_of_nonneg_right hi (by positivity))


/-- The two majorants on the mixed measure, before composition. The
first field is the vertical derivative by `StripSourceResidual.smooth_raw`.
The rough majorant retains the full H4 exponential with its explicit
prefactor, and after absorption it still covers the reciprocal early weight. -/
theorem weighted_envelopes (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc : 0 < c₁) (h₀ : c₀ ≤ c₁/16) :
    ∀ᶠ l : ℝ in atTop, ∀ (D : LateData α C c₁ lo m l)
      (hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1) (n : ℕ),
    let d := D.input hα ha hC hm hlo hΞ
    let ω := base l c₀ D.f n
    let P₀ := (smooth d).control
    let P₁ := StripSourceResidual.control d
    Integrable P₀ mixed ∧ Integrable P₁ mixed ∧
    (∀ j : ℤ, P₀ j = 0 ∧ P₁ j = 0) ∧
    (∀ t k, TimeWeight.weight (d.f/16) (d.a t) k * ((smooth d).field t).ψ k ≤ P₀ k ∧
      TimeWeight.weight (d.f/16) (d.a t) k * (StripSourceResidual.field d t).ψ k ≤ P₁ k) ∧
    (∫ k, P₀ k ∂mixed) ≤ epsilon l^2 ∧
    (∫ k, P₁ k ∂mixed) / ω ≤ ExteriorJets.massCost α D.f * (q l ^ StripTimes.exponent α)^2 *
      (Widths.Rb α l * Real.exp (-(c₁ * nextScale l))) / ω ∧
    (∫ k, P₁ k ∂mixed) / ω ≤ Real.exp (-(c₁ * nextScale l)/2) / ω ∧
    Real.exp (-(c₁ * nextScale l)/2) / ω ≤ epsilon l^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),envelopes hα ha hC hm hlo hc h₀] with l hl h
  intro D hΞ n d ω P₀ P₁
  have : Nonempty (Icc D.t₀ D.T) := ⟨⟨D.t₀,left_mem_Icc.mpr D.late.rescale.start⟩⟩
  have hω : 0 < ω := base_pos hl c₀ D.f n
  obtain ⟨hS,hR,hω',_,_⟩ := h D hΞ n
  obtain ⟨hi₀,h₀'⟩ := (smooth d).control_mass
  obtain ⟨hi₁,h₁'⟩ := StripSourceResidual.density_mass d
  have h₁ : (∫ k, P₁ k ∂mixed) = ∫ k, density d k := Mixed.integral_ofDensity hi₁
  refine ⟨hi₀,Mixed.integrable_ofDensity_iff.mpr hi₁,
    fun j => ⟨(smooth d).control_int j,Mixed.ofDensity_int _ _⟩,
    fun t k => ⟨(smooth d).control_bounds t k,StripSourceResidual.matched d t k⟩,
    h₀'.trans hS,?_,?_,hω'⟩
  · rw [h₁]
    exact div_le_div_of_nonneg_right h₁' hω.le
  rw [h₁]
  exact hR

end Gsqg.Plane.RealStrip.LateSourceExterior
