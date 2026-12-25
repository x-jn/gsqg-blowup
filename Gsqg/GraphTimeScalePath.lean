module

public import Gsqg.GraphTimeScaleCharge
public import Gsqg.SlowContinuous

@[expose] public section

/-! Continuous time representatives of the two nonlinear operators in
Lemma 3.20(c), via compact exhaustion as in Remark 3.2. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Gsqg.GraphTimeScale

open VerticalJet (Jet)
open GraphFrequency (StripMeasure)
open Multilinear (frequencies)
open ModeIntegral (Family)
open GraphScaleSeries (diagonal alternate Change)
open GraphScaleSum (truncated)
open GraphTameHigh (Profile)
open KernelFrequency (Output)

variable {T X : Type*} [TopologicalSpace T] [SecondCountableTopology T]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {m n : ℕ} {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} [SigmaFinite μ]

local instance compactPiece (K : CompactExhaustion T) (j : ℕ) : CompactSpace (K j) :=
  isCompact_iff_compactSpace.mp (K.isCompact j)

/-- Measurability by specialization of joint continuity in the tuple
and the vector of vertical jets. -/
theorem coefficient_measurable (P : Family (Fin n) E m) :
    StronglyMeasurable (P.coefficientJet 0) := by
  let A := (Fin n → ℝ) × (Fin n → Jet E m)
  let R : A → Family (Fin n) E m := fun a =>
    { P with A := fun i _ => a.2 i, measurable := fun _ => stronglyMeasurable_const }
  have hc : Continuous fun a : A => (R a).coefficientJet 0 a.1 :=
    SlowContinuous.continuous R Prod.fst
      (α := P.α) (χ := P.χ) (c := P.c) (q := P.q)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      continuous_const continuous_fst (fun i => (continuous_apply i).comp continuous_snd)
  have hm : Measurable fun k : Fin n → ℝ => (k, fun i => P.A i (k i)) :=
    measurable_id.prodMk (Measurable.of_eval fun i =>
      (P.measurable i).measurable.comp (measurable_pi_apply i))
  have he : P.coefficientJet 0 = (fun a : A => (R a).coefficientJet 0 a.1) ∘
      (fun k : Fin n → ℝ => (k, fun i => P.A i (k i))) := by
    funext k
    apply VerticalJet.coord_zero_injective E m P.pieces P.unique
    rw [← VerticalJet.component_val E m 0,Fin.val_zero]
    apply ContinuousMap.ext
    intro y
    rw [P.coefficientJet_zero,Function.comp_apply]
    simp only [Family.coefficientJet_zero, Family.term,Multilinear.spectral,Multilinear.mode,R]
  rw [he]
  exact hc.comp_stronglyMeasurable hm.stronglyMeasurable

section Push
variable [T2Space T] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {M : (Fin n → ℝ) → C(T,X)} {D : (Fin n → ℝ) → ℝ≥0∞}

omit [SigmaFinite μ] [NormedSpace ℂ X] [CompleteSpace X] in
theorem path_integrable (K : CompactExhaustion T)
    (hM : ∀ t, StronglyMeasurable (fun k => M k t))
    (hD : (∫⁻ k, D k ∂frequencies (Fin n) μ) < ⊤)
    (hb : ∀ k t, ‖M k t‖ₑ ≤ D k) (i : ℕ) :
    Integrable (fun k => (M k).restrict (K i)) (frequencies (Fin n) μ) := by
  refine ⟨?_,lt_of_le_of_lt (lintegral_mono ?_) hD⟩
  · apply StronglyMeasurable.aestronglyMeasurable
    apply Measurable.stronglyMeasurable
    apply ContinuousMap.measurable_iff_eval.mpr
    exact fun t => (hM t).measurable
  · intro k
    by_cases h : D k = ⊤
    · simp [h]
    change ‖(M k).restrict (K i)‖ₑ ≤ D k
    rw [← ofReal_norm,ENNReal.ofReal_le_iff_le_toReal h]
    apply (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr
    intro t
    exact (ENNReal.ofReal_le_iff_le_toReal h).mp ((ofReal_norm _).trans_le (hb k t))

/-- Integrating Banach-valued paths on successive compact sets gives
a simultaneous majorant even when the parameter interval is open. -/
theorem path_output (hm : Push.FrequencyMeasure μ) (K : CompactExhaustion T)
    (hM : ∀ t, StronglyMeasurable (fun k => M k t))
    (hD : (∫⁻ k, D k ∂frequencies (Fin n) μ) < ⊤)
    {C : ℝ≥0∞} {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (he : D = fun k => C * g k) (hb : ∀ k t, ‖M k t‖ₑ ≤ D k) :
    ∃ Y : ℝ → C(T,X), (∀ᵐ k ∂μ, ∀ t, ‖Y k t‖ₑ ≤ C * pushed μ g k) ∧
      ∀ t (H : ℝ → X), Integrable H μ → Push.Represents μ (fun k => M k t) H →
        (fun k => Y k t) =ᵐ[μ] H := by
  have hi := path_integrable K hM hD hb
  choose G hG using fun i => KernelFrequency.output hm (hi i)
  have hr := fun i => Push.represents_of_tests (hG i).tests
  obtain ⟨Y,hY⟩ := Push.glue K M G hi (fun i => (hG i).result) hr
  refine ⟨Y,?_,?_⟩
  · have h (i : ℕ) : ∀ᵐ k ∂μ, ‖G i k‖ₑ ≤ C * pushed μ g k := by
      have h' := pointwise hm (hG i) (w := fun _ => 1) measurable_const (C := C) hg
      simp only [mul_one] at h'
      apply h'
      intro k
      change ‖(M k).restrict (K i)‖ₑ ≤ C * g k
      by_cases hd : C * g k = ⊤
      · simp [hd]
      rw [← ofReal_norm,ENNReal.ofReal_le_iff_le_toReal hd]
      apply (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr
      intro t
      have htk := hb k t
      rw [he] at htk
      exact (ENNReal.ofReal_le_iff_le_toReal hd).mp ((ofReal_norm _).trans_le htk)
    filter_upwards [hY,ae_all_iff.mpr h] with k hk hk'
    intro t
    obtain ⟨i,ht⟩ := K.exists_mem t
    specialize hk' i
    rw [← hk i] at hk'
    exact (eNorm_le_iff_norm_le.mpr
      ((Y k).restrict (K i) |>.norm_coe_le_norm ⟨t,ht⟩)).trans hk'
  · intro t H hH hrep
    obtain ⟨i,ht⟩ := K.exists_mem t
    let u : K i := ⟨t,ht⟩
    let A := ContinuousMap.evalCLM ℂ (M := X) u
    refine EventuallyEq.trans ?_
      (Push.Represents.compatible A (hi i) (hG i).result hH (hr i) hrep)
    filter_upwards [hY] with k hk
    rw [← hk i]
    rfl

end Push

variable [T2Space T] {r l : T → ℝ} {χ : ℝ → ℝ} {b : ℝ}
  {f : T → ℝ → Jet E (m+1)} (Q : Profile E (m+1))

/-- All evaluations of a degree represent genuine multilinear coefficients.
The comparison with an individual output uses setwise Fourier identities. -/
theorem mode_path (hm : StripMeasure μ) (K : CompactExhaustion T)
    (h : Input μ r Q.L f) (hl : ∀ t, 0 ≤ l t) (hc : Continuous l)
    (hu : ∀ t, l t ≤ 2*Q.L) (hχ : Change χ b) (j : ℕ) :
    ∃ Y : ℝ → C(T,Jet E m), (∀ᵐ k ∂μ, ∀ t, ‖Y k t‖ₑ ≤ modeBound Q 1 μ r f j k) ∧
      ∀ t (H : ℝ → Jet E (m+1)), Integrable H μ →
        (∀ x (y : E), VerticalJet.component E (m+1) 0 (StarProduct.synth μ H x) y =
          (alternate (diagonal Q (h.meas t) j) (hl t) hχ).form μ 0 x y) →
        (fun k => Y k t) =ᵐ[μ] (fun k => ModeVarying.lower (Nat.le_succ m) (H k)) := by
  let P (t : T) := alternate (diagonal Q (h.meas t) j) (hl t) hχ
  let A := ModeVarying.lower (E := E) (Nat.le_succ m)
  have hcont (k : Fin (j+2) → ℝ) : Continuous fun t => (P t).coefficientJet 0 k :=
    SlowContinuous.continuous P (fun _ => k)
      (α := Q.α) (χ := χ) (c := Q.c) (q := Q.w)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hc continuous_const (fun i => h.path _)
  let M (k : Fin (j+2) → ℝ) : C(T,Jet E m) :=
    ⟨fun t => truncated (P t) k,A.continuous.comp (hcont k)⟩
  have hM (t : T) : StronglyMeasurable (fun k => M k t) :=
    A.continuous.comp_stronglyMeasurable (coefficient_measurable (P t))
  let D := fun k => price Q 1 j * common r Q.L f (j+2) k
  have hD : (∫⁻ k, D k ∂frequencies (Fin (j+2)) μ) < ⊤ := by
    have hv := modeBound_integral Q hm h zero_lt_one j
    simp only [modeBound] at hv
    rw [lintegral_const_mul _ (pushed_meas ..),pushed_mass hm.frequency,
      ← lintegral_const_mul _ (common_meas h.meas h.path ..)] at hv
    have := GraphScaleSeries.coefficient_finite Q.α Q.c Q.w m 1
    have := h.finite
    exact hv.trans_lt (by finiteness)
  have hb (k) (t : T) : ‖M k t‖ₑ ≤ D k := by
    have hw := GraphScaleSum.weighted (diagonal Q (h.meas t) j) rfl (hl t) hχ (hu t) (r t) k
    refine le_trans (le_mul_of_one_le_right' (AnalyticGraph.one_le_joint 1 (h.radius t) (l t) (∑ i, k i))) ?_
    exact hw.trans (mul_le_mul_right (charge_le h.radius Q.L f (j+2) t k) _)
  obtain ⟨Y,hY,hrep⟩ := path_output hm.frequency K hM hD
    (C := price Q 1 j) (common_meas h.meas h.path r Q.L (j+2)) rfl hb
  refine ⟨Y,hY,?_⟩
  intro t H hH he
  have hi (i) : AnalyticGraph.IsGraph μ 1 0 (P t).lambda ((P t).A i) := by
    have ht : AnalyticGraph.IsGraph μ 2 (r t) Q.L (f t) :=
      ⟨(h.meas t).aestronglyMeasurable,(at_time μ 2 r Q.L f t).trans_lt h.finite⟩
    refine ⟨ht.measurable,?_⟩
    exact (TameNorm.compare_mass (hl t) Q.scale (by norm_num : (1:ℝ) ≤ 2) (hu t) _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ht.mono (by decide : 1 ≤ 2) (h.radius t)).finite)
  obtain ⟨U,hU,hHU⟩ := GraphScaleSum.output (P t) hm hi hH he
  refine EventuallyEq.trans (hrep t (fun k => A (U k)) (A.integrable_comp hU.result) ?_) ?_
  · intro S hS
    exact (A.integral_comp_comm hU.result.integrableOn).trans
      ((congrArg A (Push.represents_of_tests hU.tests S hS)).trans
        (A.integral_comp_comm hU.source.integrableOn).symm)
  · filter_upwards [hHU] with k hk
    rw [hk]

/-- Summing the continuous outputs uses a single null set. The geometric
estimate is applied to the integral of a sum of nonnegative functions. -/
theorem series_path (hm : StripMeasure μ) (K : CompactExhaustion T)
    (h : Input μ r Q.L f) (hl : ∀ t, 0 ≤ l t) (hc : Continuous l)
    (hu : ∀ t, l t ≤ 2*Q.L) (hχ : Change χ b) :
    ∃ Y : ℝ → C(T,Jet E m), ∀ t (H : ℕ → ℝ → Jet E (m+1)), (∀ j, Integrable (H j) μ) →
      (∀ j x (y : E), VerticalJet.component E (m+1) 0 (StarProduct.synth μ (H j) x) y =
        (alternate (diagonal Q (h.meas t) j) (hl t) hχ).form μ 0 x y) →
      (fun k => Y k t) =ᵐ[μ] GraphScaleSum.limit H := by
  classical
  choose U hU hrep using mode_path Q hm K h hl hc hu hχ
  let D (k : ℝ) (j : ℕ) := modeBound Q 1 μ r f j k
  have hs : (∫⁻ k, ∑' j, D k j ∂μ) < ⊤ := by
    have := GraphScaleSeries.constant_finite Q.α Q.c Q.w m 1
    have := h.finite
    exact (total_bound Q hm h zero_lt_one).trans_lt (by finiteness)
  have hd := ae_lt_top' (AEMeasurable.tsum fun j =>
    (modeBound_meas Q 1 μ r f j).aemeasurable) hs.ne
  let sum (k : ℝ) (t : T) := ∑' j, U j k t
  have hcont : ∀ᵐ k ∂μ, Continuous (sum k) := by
    filter_upwards [hd,ae_all_iff.mpr hU] with k hk hk'
    refine continuous_tsum (f := fun j t => U j k t) (fun j => (U j k).continuous)
      (ENNReal.summable_toReal hk.ne) ?_
    intro j t
    exact (ENNReal.ofReal_le_iff_le_toReal ((le_tsum (D k) j).trans_lt hk).ne).mp
      ((ofReal_norm _).trans_le (hk' j t))
  let Y (k : ℝ) : C(T,Jet E m) := if h : Continuous (sum k) then ⟨sum k,h⟩ else 0
  refine ⟨Y,fun t H hH he => ?_⟩
  filter_upwards [hcont,ae_all_iff.mpr fun j => hrep j t (H j) (hH j) (he j)] with k hk heq
  rw [show Y k = ⟨sum k,hk⟩ from dite_eq_left hk]
  exact tsum_congr heq

end Gsqg.GraphTimeScale
