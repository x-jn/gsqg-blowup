module

public import Gsqg.Plane.RealStrip.LateSourceExterior.Base
public import Gsqg.Plane.RealStrip.LateSourceExterior.Price

@[expose] public section

/-!
# Exterior source for comparison with zero exterior fields

Evaluate the very same physical source on the real correction ball.
Its value at zero correction splits into the two exterior residuals.
For its change from zero, take the common majorant of the segment
integral before the contraction estimate absorbs powers of Q.
-/
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.LateSourceExterior

open Weighted (Front)
open Mixed (mixed)
open LateSpace (Params)
open Correction (Space)
open LateContraction (ball)
open Gsqg.LateSourcePhysical (read)
open StripTimes (q epsilon nextScale)
open Gsqg.SourceCutoffPrice (Matching)
open Gsqg.SourceQuadraticWindows (cap Physical)
open ModeLeibniz (profile)
open StripSourceAverage (Majorant total star_total common late_costs)
open StripSourceResidual (Solution start back dilation base base_pos atoms atoms_control
  waveCap sixth seventh sixth_total seventh_total seventh_measurable)
open StripSourceSix (LateData count width)
open Gsqg.StripSourceTransfer (Coeff Span align initial scale)
open Gsqg.Plane.RealStrip.StripSourceTransfer (control control_room change change_total
  cost direction_solution difference)

set_option maxRecDepth 10000
set_option maxHeartbeats 1250000

variable {F : Front} {p : Params} {α C c₀ c₁ lo m l f hi A Cb Λ : ℝ}
    {lam shear : ℝ → ℝ} {n₆ n₇ : ℕ}

/-- Transport the two costs along the identification of the actual strip
clock with the parameters of the linear solver. -/
private theorem aligned_price {a μ T h r₀ ω : ℝ} {G : Majorant}
    (m : Matching p l f)
    (ha : p.a = a) (hμ : p.μ = μ) (ht : p.T = T) (hh : p.h = h)
    (hr : p.r₀ = r₀) (hω : p.ω = ω) (hn : p.n₇ = n₇)
    {P : Icc a 0 → ℝ → profile F.ε → ℂ}
    (hA : 0 ≤ A) (hg : AEMeasurable G mixed) (hb : total G ≤ ENNReal.ofReal A)
    (hs : ∃ W, Solution F l μ T h r₀ ω a n₇ lam p.ρ G P W) :
    WindowPrice p lam (read (F := F) (p := p) (P ∘ align ha)) (2*A) := by
  subst a μ T h r₀ ω n₇
  exact window_price m hA hg hb hs

private theorem at_zero (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc : 0 < c₁) (h₀ : c₀ ≤ c₁/16)
    (hA : 0 ≤ A) (hB : 0 ≤ Cb) :
    ∀ᶠ l : ℝ in atTop, ∀ (hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1)
      (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {F : Front} {n₆ n₇ : ℕ} {Λ : ℝ} {shear : ℝ → ℝ}
      {B : Icc (start D) 0 → Coeff F} {x : ℝ → ℤ → SourceTail.J F 1}
      {G : Majorant} {g : ℤ → ℝ},
    Matching p l D.f → Physical p c₀ D.f Λ n₆ n₇ (dilation D) shear →
    StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g →
    let d := D.input hα ha hC hm hlo hΞ
    let E := (1+lo⁻¹)*epsilon l^2
    WindowPrice p (dilation D) (physical D hs d B x 0) (2*(A*(16*E)) + 2*(16*E)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),StripSourceResidual.room_eventually A Cb,
    envelopes hα ha hC hm hlo hc h₀] with l hl hroom henv
  intro hΞ D p hs F n₆ n₇ Λ shear B x G g hp w H d E
  have : Nonempty (Icc D.t₀ D.T) := ⟨⟨D.t₀,left_mem_Icc.mpr D.late.rescale.start⟩⟩
  obtain ⟨hμ,ht,hh,hb,hω⟩ := clock hp w
  have hgraph := H.graphs hα ha hC hm hlo hΞ hB hl hroom
  have hlam : ∀ s ∈ Icc (start D) 0, 0 ≤ dilation D s :=
    fun s ht => (D.late.coefficients.pos s ht).1.le
  obtain ⟨s₆,s₇⟩ := StripSourceResidual.residuals H.prices H.before hlam H.measurable hgraph
  obtain ⟨_,_,_,hM,hR⟩ := henv D hΞ n₆
  have h₆ := sixth_total d hA (atoms_control H.wave).2 hgraph.room hM
  have h₇ := seventh_total d (base_pos hl c₀ D.f n₆) hgraph.room hR
  have hE : 0 ≤ E := by unfold E; positivity
  rw [physical_zero D hs d H]
  refine WindowPrice.add
    (aligned_price hp hs hμ ht hh hb hω w.seven (by positivity)
      (Wiener.measurable_star ..).aemeasurable h₆ s₆)
    (aligned_price hp hs hμ ht hh hb hω w.seven (by positivity)
      (seventh_measurable d _ _) h₇ s₇) ?_
  intro s h
  exact (SourceQuadraticWindows.positive w.slab
    ⟨s,h.1,h.2.trans (neg_nonpos.mpr hp.positive.le)⟩).le

/-- The correction contributes one factor of the polynomial slot bound.
The analytic segment integral is still evaluated at a common time. -/
private theorem from_zero (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hc : 0 < c₀) (hB : 0 ≤ Cb)
    (F : Front) (hi Λ A : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ (hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1)
      (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {shear : ℝ → ℝ} {B : Icc (start D) 0 → Coeff F}
      {x : ℝ → ℤ → SourceTail.J F 1} {G : Majorant} {g : ℤ → ℝ},
    D.f ≤ hi → Matching p l D.f →
    Physical p c₀ D.f Λ n₆ n₇ (dilation D) shear →
    StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g →
    let d := D.input hα ha hC hm hlo hΞ
    let E := (1+lo⁻¹)*epsilon l^2
    ∀ z : Space F p, ‖z‖ ≤ ball p.Q →
    WindowPrice p (dilation D) (physical D hs d B x z - physical D hs d B x 0)
      (2 * ((2 * p.Q ^ SourceCutoff.power n₇) * (16 * E))) := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [eventually_gt_atTop (0:ℝ),Gsqg.StripSourceTransfer.room₀ A Cb,
    late_costs hα ha hC hm hlo hc₁ 0,
    hL.eventually (SourceQuadraticWindows.valid hc n₆ n₇ Λ),
    SourceQuadraticWindows.budget hi (K := 0) le_rfl] with l hl hroom hx hy hcap
  obtain ⟨_,hx⟩ := hx
  intro hΞ D p hs shear B x G g hf hp w H d E z hz
  have hD := Gsqg.StripSourceTransfer.Data.of_residual hα ha hC hm hlo hΞ hB hl hs H hroom
  let K := G + waveCap (2*StripWave.terminal (nextScale l)) g
  have hQ := zero_lt_one.trans_le p.w.large
  have hb : 0 ≤ ball p.Q := Real.rpow_nonneg hQ.le _
  have hsmall : cap hi p.L * (‖z‖ + ‖(0 : Space F p)‖) ≤ 1/64 := by
    rw [hp.L,norm_zero,add_zero]
    apply (hcap (a := ‖z‖) (norm_nonneg _) ?_).small
    rw [two_mul,← hp.Q]
    exact hz.trans (le_add_of_nonneg_right hb)
  have hroom' := control_room hD.room z 0 hsmall
  have hcost := (hx D K (control hi z) (control hi 0) hroom').1
  have hbound : ‖z‖ ≤ 1 := hz.trans (Real.rpow_le_one_of_one_le_of_nonpos
    p.w.large (by norm_num : -(1/7:ℝ) ≤ 0))
  have hZ : total (change l (z-0)) ≤ ENNReal.ofReal (2 * p.Q ^ SourceCutoff.power n₇) := by
    refine (change_total _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [scale,sub_zero,w.seven,← hp.Q]
    exact mul_le_of_le_one_right (by positivity) hbound
  have ht : total (cost d K hi l z 0) ≤
      ENNReal.ofReal ((2 * p.Q ^ SourceCutoff.power n₇) * (16 * E)) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p.Q ^ SourceCutoff.power n₇)]
    exact (star_total ..).trans (mul_le_mul' hZ hcost)
  have hsol := direction_solution hp w (hy hp.L w) hf hD z 0 hroom'
    (ht.trans_lt ENNReal.ofReal_lt_top)
  rw [physical_sub]
  have hE : 0 ≤ E := by unfold E; positivity
  exact window_price hp (by positivity) (Wiener.measurable_star ..).aemeasurable ht hsol

/-- Cost of the entire physical exterior, uniformly on the correction ball.
The constants and exponent are fixed before selecting the strip datum. -/
theorem comparison (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hc : 0 < c₀) (h₀ : c₀ ≤ c₁/16)
    (hA : 0 ≤ A) (hB : 0 ≤ Cb) (F : Front) (hi Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ (hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1)
      (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {shear : ℝ → ℝ} {B : Icc (start D) 0 → Coeff F}
      {x : ℝ → ℤ → SourceTail.J F 1} {G : Majorant} {g : ℤ → ℝ},
    D.f ≤ hi → Matching p l D.f →
    Physical p c₀ D.f Λ n₆ n₇ (dilation D) shear →
    StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g →
    let d := D.input hα ha hC hm hlo hΞ
    ∀ z : Space F p, ‖z‖ ≤ ball p.Q →
    WindowPrice p (dilation D) (physical D hs d B x z)
      (32 * (A+3) * (1+lo⁻¹) * epsilon l^2 * p.Q ^ SourceCutoff.power n₇) := by
  filter_upwards [at_zero hα ha hC hm hlo hc₁ h₀ hA hB,
    from_zero hα ha hC hm hlo hc₁ hc hB F hi Λ A n₆ n₇] with l hzero hchange
  intro hΞ D p hs shear B x G g hf hp w H d z hz
  have hlam (s : ℝ) (h : s ∈ Icc p.a (-p.T)) : 0 ≤ dilation D s :=
    (SourceQuadraticWindows.positive w.slab
      ⟨s,h.1,h.2.trans (neg_nonpos.mpr hp.positive.le)⟩).le
  have hu := (hchange hΞ D hs hf hp w H z hz).add (hzero hΞ D hs hp w H) hlam
  rw [sub_add_cancel] at hu
  refine hu.raise ?_
  have hpow : 1 ≤ p.Q ^ SourceCutoff.power n₇ := one_le_pow₀ p.w.large
  have hm' := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 32 * (A+1) * ((1+lo⁻¹) * epsilon l ^ 2) by positivity)
  linarith only [hm']

end Gsqg.Plane.RealStrip.LateSourceExterior
