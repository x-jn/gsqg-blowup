module

public import Gsqg.LateSourceExteriorData

@[expose] public section

/-!
# The common late input to the three estimates in Lemma 5.8

All bounds are taken at the strip radius at the same time as the
coefficient. Only the background uses a density with respect to dk.
-/
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.LateSourceExteriorData
open Weighted (Front both)
open Mixed (mixed assemble)
open StarProduct (synth)
open VerticalJet (coordCLM)
open LateSpace (Params)
open SourceCouplingInputs (Stage Regular FieldPath)
open SourceTail (J travel majorant)
open StripSourceResidual (reindex start dilation)
open StripSourceSix (LateData Input)
open StripSourceTransfer (Coeff Span)
open StripSourceAverage (Majorant Bound total value)
open StripTimes (epsilon nextScale)
open SourceCutoffPrice (Matching)
open SourceQuadraticWindows (Physical)
open ModeLeibniz (profile)
open StripLinearLow (weight)

set_option maxRecDepth 6000
set_option maxHeartbeats 850000

variable {F : Front} {p : Params} {α C c₀ c₁ l lo m f Λ U V N A M : ℝ}
  {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}
  {u : FieldPath F} {z : ℝ → J F 1} {Z : ℕ → ℤ → J F 2} {v : J F 1}

section Data

structure External (D : LateData α C c₁ lo m l) : Prop where
  rate : ContinuousOn (TimeChange.speed α D.H D.T D.g) (Icc D.t₀ D.T)
  smooth : ∀ j ≤ ExteriorSmooth.order (StripSourceSix.count m l),
    Measurable (fun t : Icc D.t₀ D.T × ℝ => ExteriorSmooth.evalJets (D.φ t.1) j t.2)
  rough : Continuous D.θ

theorem background_continuous (h : Regular p u) (hG : total (cap p u) < ⊤)
    (X : ℝ) (y : profile F.ε) :
    Continuous (fun s : Span p => value (lift (u s)) X y) := by
  refine continuous_synthesis (F := F) (I := Span p) (f := fun s => lift (u s))
    (r := fun s => p.ρ s) (G := cap p u)
    (fun s => ⟨lift_integrable h hG s,bound u s⟩)
    (cap_measurable h).aemeasurable hG
    (fun s => (p.radius s ⟨p.ha.1.trans s.property.1,s.property.2⟩).1) ?_ X y
  intro k
  exact (reindex (KernelProfile.both_eq F)).continuous.comp (h.cont k).domRestrict

theorem travel_continuous (hp : Matching p l f)
    (h : Stage p lam u z Z v f M U V A N Λ l)
    (hw : SourceTail.Bound (Icc p.a 0) 2 p.ρ (weight p.T p.h p.r₀ p.ω)
      (travel z p.L f Z) (waveCost U V N) (majorant (U/16) (1+V) p.L f Z))
    (X : ℝ) (y : profile F.ε) :
    Continuous (fun s : Span p =>
      value (StripSourceResidual.wave F (travel z p.L f Z s)) X y) := by
  obtain ⟨hg,hg'⟩ := StripSourceResidual.atoms_control hw
  have hr (s : Span p) := (p.radius s ⟨p.ha.1.trans s.property.1,s.property.2⟩).1
  refine continuous_synthesis (F := F) (I := Span p) (r := fun s => p.ρ s)
    (f := fun s => StripSourceResidual.wave F (travel z p.L f Z s))
    (G := StripSourceResidual.waveCap (2*p.r₀) (majorant (U/16) (1+V) p.L f Z))
    ?_ ?_ ?_ hr (wave_cont h) X y
  · intro s
    have hn := p.w.omega.le.trans (p.w.low s)
    exact ⟨(StripSourceResidual.wave_control hw s.property hn (hr s)).1,
      StripSourceResidual.wave_bound hw s.property hn (hr s)
        (StripSourceResidual.weight_bound hp.prices s.property.2)⟩
  · exact aemeasurable_const.fun_mul hg
  · rw [StripSourceResidual.waveCap,StripSourceAverage.bump_total ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg'.trans_lt ENNReal.ofReal_lt_top)

theorem combine {I : Type*} [TopologicalSpace I] {b g : I → Coeff F}
    (hb : ∀ s, Integrable (b s) mixed) (hg : ∀ s, Integrable (g s) mixed)
    (hr : ∀ s X y, value (b s) X y = ((value (b s) X y).re : ℂ))
    (hs : ∀ s X y, value (g s) X y = ((value (g s) X y).re : ℂ))
    (hc : ∀ X y, Continuous (fun s => value (b s) X y))
    (hd : ∀ X y, Continuous (fun s => value (g s) X y)) :
    (∀ s X y, value (b s + g s) X y = ((value (b s + g s) X y).re : ℂ)) ∧
    (∀ X y, Continuous (fun s => (value (b s + g s) X y).re)) := by
  constructor
  · intro s X y
    rw [plus (hb s) (hg s),Complex.add_re,Complex.ofReal_add]
    exact congrArg₂ (· + ·) (hr s X y) (hs s X y)
  intro X y
  refine (Complex.continuous_re.comp ((hc X y).add (hd X y))).congr fun s => ?_
  exact congrArg Complex.re (plus (hb s) (hg s) X y).symm

theorem price (hp : Matching p l f) (w : Physical p c₀ f Λ n₆ n₇ lam shear) :
    SourceCutoff.Prices l ((nextScale l)^40)⁻¹ (FirstScale.duration c₀ f (nextScale l))
    (FirstScale.growth f (nextScale l)) (StripWave.terminal (nextScale l))
    (StripSourceResidual.base l c₀ f n₆) n₆ n₇ := by
  obtain ⟨hμ,ht,hh,hb,hω⟩ := LateSourceExterior.clock hp w
  rw [← hμ,← ht,← hh,← hb,← hω,← w.six,← w.seven]
  exact hp.prices

theorem time_bound (D : LateData α C c₁ lo m l)
    (hs : p.a = start D)
    (hp : Matching p l D.f) (w : Physical p c₀ D.f Λ n₆ n₇ lam shear)
    {x : ℝ → ℤ → J F 1} {g : ℤ → ℝ}
    (hw : SourceTail.Bound (Icc p.a 0) 2 p.ρ (weight p.T p.h p.r₀ p.ω) x A g) :
    SourceTail.Bound (Icc (start D) 0) 2 p.ρ
        (weight (FirstScale.duration c₀ D.f (nextScale l)) (FirstScale.growth D.f (nextScale l))
          (StripWave.terminal (nextScale l)) (StripSourceResidual.base l c₀ D.f n₆)) x A g := by
  obtain ⟨_,ht,hh,hb₀,hω⟩ := LateSourceExterior.clock hp w
  rw [← hs,← ht,← hh,← hb₀,← hω]
  exact hw

theorem before (D : LateData α C c₁ lo m l)
    (hs : p.a = start D)
    (hp : Matching p l D.f) (w : Physical p c₀ D.f Λ n₆ n₇ lam shear) :
    start D ≤ -FirstScale.duration c₀ D.f (nextScale l) := by
  rw [← hs,← (LateSourceExterior.clock hp w).2.1]
  exact w.slab.join.1

set_option maxHeartbeats 1000000 in
/-- The residual data need no new price on the frequencies. The stage
is the one used in the estimate for the quadratic remainder. -/
theorem of_stage (D : LateData α C c₁ lo m l)
    (he : F.ε ≤ 1/10) (hs : p.a = start D) (hD : External D)
    (hp : Matching p l D.f)
    (w : Physical p c₀ D.f Λ n₆ n₇ (dilation D) shear)
    (h : Stage p (dilation D) u z Z v D.f M U V A N Λ l)
    (hf : D.f ≤ U) (hV : 0 ≤ V)
    (hu : ∀ s X y, value (background D u s) X y = ((value (background D u s) X y).re : ℂ))
    (hx : ∀ s ≤ (0:ℝ), ∀ X y,
      let Y := value (StripSourceResidual.wave F (travel z p.L D.f Z s)) X y
      Y = (Y.re : ℂ)) :
    StripSourceResidual.Data D F c₀ M (waveCost U V N) n₆ n₇ p.ρ
      (background D u) (travel z p.L D.f Z) (cap p u) (majorant (U/16) (1+V) p.L D.f Z) := by
  have hb := budget w h
  have hG := hb.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_,hm,hr⟩ := StripSourceTransfer.radius hp w.slab.frequency w.slab.join.1
  have hw := wave_bound w h hf hV (fun s => (hr s).2)
  let a : Icc (start D) 0 → Span p := fun s => ⟨s,by rw [Span,hs]; exact s.property⟩
  have ha : Continuous a := continuous_subtypeVal.subtype_mk _
  let B := background D u
  let W := StripSourceResidual.travel F D (travel z p.L D.f Z)
  have hi (s : Icc (start D) 0) : Integrable (B s) mixed :=
    lift_integrable h.slow hG (a s)
  have hj (s : Icc (start D) 0) : Integrable (W s) mixed :=
    (StripSourceResidual.wave_control (s := (a s).val) hw (a s).property
      (p.w.omega.le.trans (p.w.low (a s))) (hr (a s)).1).1
  have pull (g : ℝ → ℂ) (h : Continuous (fun s : Span p => g s)) :
      Continuous (fun s : Icc (start D) 0 => g s) := h.comp ha
  have hc (X : ℝ) (y : profile F.ε) :
      Continuous (fun s => value (B s) X y) :=
    pull (fun t => value (lift (u t)) X y) (background_continuous h.slow hG X y)
  have hd (X : ℝ) (y : profile F.ε) :
      Continuous (fun s => value (W s) X y) :=
    pull (fun t => value (StripSourceResidual.wave F (travel z p.L D.f Z t)) X y)
      (travel_continuous hp h hw X y)
  have hjoin := combine (I := Icc (start D) 0) (F := F) (b := B) (g := W) hi hj hu
    (fun s => hx s s.property.2) hc hd
  exact ⟨he,price hp w,before D hs hp w,fun s => hr (a s),hm,
    fun s => ⟨hi s,bound u (a s)⟩,hb,time_bound D hs hp w hw,fun X y => (hc X y).measurable,
    hjoin.1,hjoin.2,hD.rate,hD.smooth,hD.rough⟩

end Data
end Gsqg.LateSourceExteriorData
