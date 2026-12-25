module

public import Gsqg.GraphTimeScalePath

@[expose] public section

/-! The second uniform-in-time inequality following Lemma 3.20(c),
including the normalized form when the two scales agree. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace Gsqg.GraphTimeScale
open VerticalJet (Jet component)
open GraphFrequency (StripMeasure)
open GraphTameHigh (Profile)
open GraphScaleSeries (diagonal alternate Change error Represents)
open GraphScaleSum (Sums)
open AnalyticGraph (dX IsGraph mass)
open StarProduct (synth)
open Wiener (analytic)

variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T]
  {m : ℕ} {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} [SigmaFinite μ]
  {r l : T → ℝ} {χ : ℝ → ℝ} {b L : ℝ}
  {f : T → ℝ → Jet E (m+1)} (Q : Profile E (m+1))

def eta (Q : Profile E (m+1)) (b : ℝ) (l : T → ℝ) (t : T) :=
  |l t - Q.L| + error Q.α b

omit [TopologicalSpace T] [SecondCountableTopology T] [CompactSpace E] in
theorem eta_nonneg (hχ : Change χ b) (l : T → ℝ) (t : T) : 0 ≤ eta Q b l t :=
  add_nonneg (abs_nonneg _) (Real.rpow_nonneg hχ.nonneg _)

/-- The scale error is extracted before summing over all degrees. -/
theorem mode_error (hm : StripMeasure μ) (h : Input μ r Q.L f) (hQ : Q.χ = fun _ => 1)
    (hχ : Change χ b) (hL : 0 < L) (hL' : L ≤ Q.L)
    (t : T) (hl : 0 ≤ l t) (hu : l t ≤ 2*Q.L)
    (j : ℕ) {D : ℝ → Jet E m}
    (hD : Represents (diagonal Q (h.meas t) j) μ hl hχ D) :
    ∀ᵐ k ∂μ, ‖D k‖ₑ * analytic (r t) k ≤
      ENNReal.ofReal (eta Q b l t) * modeBound Q L μ r f j k := by
  have hu' : max Q.L (l t) ≤ 2*Q.L := max_le (by linarith [Q.scale]) hu
  have hg := common_meas h.meas h.path r Q.L (j+2)
  simp only [modeBound,← mul_assoc]
  apply pointwise hm.frequency hD.source (Wiener.measurable_analytic _) hg
  intro k
  have hp := GraphScaleSeries.charge_bound (diagonal Q (h.meas t) j) rfl hQ hχ hl
    hL hL' hu' (r t) k
  refine hp.trans (mul_le_mul' ?_ (charge_le h.radius Q.L f (j+2) t k))
  change ENNReal.ofReal (_ * (|Q.L - l t| + error Q.α b)) * _ ≤ _
  have hη : 0 ≤ |l t - Q.L| + error Q.α b := eta_nonneg Q hχ l t
  rw [abs_sub_comm,ENNReal.ofReal_mul' hη]
  unfold price eta
  rw [mul_one]
  rw [mul_comm _ (ENNReal.ofReal (|l t - Q.L| + _)),mul_assoc]
  exact le_rfl

omit [SigmaFinite μ] in
theorem graph_congr {a b : ℕ} {d e : ℝ} {u v : ℝ → Jet E a} (hu : IsGraph μ b d e u)
    (he : u =ᵐ[μ] v) : IsGraph μ b d e v := by
  refine ⟨hu.measurable.congr he,lt_of_eq_of_lt ?_ hu.finite⟩
  apply lintegral_congr_ae
  filter_upwards [he] with k hk
  rw [hk]

/-- A continuous representative of the sum, compared against each
individual fixed-time construction on the Fourier side. -/
def Matches (h : Input μ r Q.L f) (hl : ∀ t, 0 ≤ l t) (hχ : Change χ b)
    (Y : T → ℝ → Jet E m) : Prop :=
  ∀ t (H : ℕ → ℝ → Jet E (m+1)), (∀ j, Integrable (H j) μ) →
    (∀ j x (y : E), component E (m+1) 0 (synth μ (H j) x) y =
      (alternate (diagonal Q (h.meas t) j) (hl t) hχ).form μ 0 x y) →
    Y t =ᵐ[μ] GraphScaleSum.limit H

theorem section_error (hm : StripMeasure μ) (h : Input μ r Q.L f)
    (hQ : Q.χ = fun _ => 1) (hχ : Change χ b) (hL : 0 < L) (hL' : L ≤ Q.L)
    (hl : ∀ t, 0 ≤ l t) (hc : ∀ t, |l t-Q.L| ≤ Q.L/2)
    {U V : T → ℝ → Jet E m}
    (hU : Matches Q h (fun _ => Q.scale) GraphScaleSeries.uncut U)
    (hV : Matches Q h hl hχ V) (t : T) :
    Sums Q μ (r t) (h.meas t) (hl t) hχ (U t) (V t) ∧
    IsGraph μ 0 (r t) Q.L (dX Q.L (U t) - dX (l t) (V t)) ∧
    ∀ᵐ k ∂μ, ‖(dX Q.L (U t) - dX (l t) (V t)) k‖ₑ * analytic (r t) k ≤
      ENNReal.ofReal (eta Q b l t) * ∑' j, modeBound Q L μ r f j k := by
  have hr := h.radius t
  have hf := h.meas t
  have hF : IsGraph μ 2 (r t) Q.L (f t) :=
    ⟨hf.aestronglyMeasurable,(at_time μ 2 r Q.L f t).trans_lt h.finite⟩
  have hs := (cut_at_time h.meas t).trans h.tiny
  have hu : l t ≤ 2*Q.L := by linarith [(abs_le.mp (hc t)).2]
  obtain ⟨_,D,hD,_,hI,_⟩ := GraphScaleSeries.nl_lam_c_nonlinear Q hm hr hf hF hs
    hQ hχ hL hL' (hc t)
  choose G H hg hh hG hH he using fun j => (hD j).modes
  have hGalt (j x) (y : E) : component E (m+1) 0 (synth μ (G j) x) y =
      (alternate (diagonal Q hf j) Q.scale GraphScaleSeries.uncut).form μ 0 x y := by
    rw [hG]
    simp only [alternate,GraphScaleSeries.replace,GraphScale.rescale,GraphScaleSeries.diagonal,Profile.family,hQ]
  have hG' := GraphScaleSum.absolute Q hm hr hf hF hs Q.scale GraphScaleSeries.uncut
    (by linarith [Q.scale]) hg hGalt
  have hH' := GraphScaleSum.absolute Q hm hr hf hF hs (hl t) hχ hu hh hH
  have hu' := hU t G hg hGalt
  have hv' := hV t H hh hH
  have hGU := graph_congr (KernelSeries.sum_graph hG' hr) hu'.symm
  have hHV := graph_congr (KernelSeries.sum_graph hH' hr) hv'.symm
  have he' := GraphScaleSum.sum_difference hr Q.scale (hl t) hG' hH' he
  have hd : (fun k => ∑' j, D j k) =ᵐ[μ] dX Q.L (U t) - dX (l t) (V t) := by
    filter_upwards [he',hu',hv'] with k hk hku hkv
    simp only [hk,Pi.sub_apply,dX,hku,hkv]
  refine ⟨⟨hGU,hHV,?_,?_,GraphScaleSum.derivative hr Q.scale (hl t) hGU hHV⟩,
    graph_congr hI hd,?_⟩
  · intro x y
    have e : synth μ (U t) x = synth μ (GraphScaleSum.limit G) x := by
      apply integral_congr_ae
      filter_upwards [hu'] with k hk
      rw [hk]
    rw [e]
    exact GraphScaleSum.form_series (R := fun j x y => (diagonal Q hf j).form μ 0 x y)
      hr hg hG hG' x y
  · intro x y
    have e : synth μ (V t) x = synth μ (GraphScaleSum.limit H) x := by
      apply integral_congr_ae
      filter_upwards [hv'] with k hk
      rw [hk]
    rw [e]
    exact GraphScaleSum.form_series
      (R := fun j x y => (alternate (diagonal Q hf j) (hl t) hχ).form μ 0 x y)
      hr hh hH hH' x y
  · have hpt := ae_all_iff.mpr fun j => mode_error Q hm h hQ hχ hL hL' t (hl t) hu j (hD j)
    filter_upwards [hd,hpt] with k hk hb
    rw [← hk]
    refine (mul_le_mul_left eNorm_tsum_le_tsum_eNorm _).trans ?_
    rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hb

omit [SigmaFinite μ] in
theorem simultaneous {X : Type*} [NormedAddCommGroup X] {v : T → ℝ → X} {M : ℝ → ℝ≥0∞}
    (hM : ∀ᵐ k ∂μ, M k ≠ ⊤) (hc : ∀ k, Continuous (fun t => v t k))
    {a : T → ℝ} (ha : Continuous a)
    (h : ∀ t, ∀ᵐ k ∂μ, ‖v t k‖ₑ * analytic (r t) k ≤ ENNReal.ofReal (a t) * M k) :
    ∀ᵐ k ∂μ, ∀ t, ‖v t k‖ₑ * analytic (r t) k ≤ ENNReal.ofReal (a t) * M k := by
  rcases isEmpty_or_nonempty T with he|he
  · exact ae_of_all _ fun _ t => isEmptyElim t
  let Z := Set.range fun t => (t,r t)
  let : Nonempty Z := ⟨⟨_,Set.mem_range_self (Classical.choice he)⟩⟩
  let d := TopologicalSpace.denseSeq Z
  filter_upwards [hM,ae_all_iff.mpr fun i => h (d i).val.1] with k hk hd
  let S : Set Z := {z | ‖v z.val.1 k‖ₑ * analytic z.val.2 k ≤ ENNReal.ofReal (a z.val.1) * M k}
  have hs : IsClosed S := by
    refine isClosed_le ?_ ?_
    · simp only [← ofReal_norm,analytic]
      exact Continuous.ennreal_mul
        (ENNReal.continuous_ofReal.comp (((hc k).comp continuous_subtypeVal.fst).norm))
        (ENNReal.continuous_ofReal.comp (continuous_subtypeVal.snd.mul continuous_const).rexp)
        (fun _ => .inr ENNReal.ofReal_ne_top) (fun _ => .inr ENNReal.ofReal_ne_top)
    · exact Continuous.ennreal_mul
        (ENNReal.continuous_ofReal.comp (ha.comp continuous_subtypeVal.fst)) continuous_const
        (fun _ => .inr hk) (fun _ => .inr ENNReal.ofReal_ne_top)
  have hd' : Set.range d ⊆ S := by
    apply Set.range_subset_iff.mpr
    intro i
    have hz (z : Z) : r z.val.1 = z.val.2 := by
      rcases z with ⟨_,s,rfl⟩
      rfl
    have e := hd i
    rw [hz (d i)] at e
    exact e
  intro t
  let z : Z := ⟨(t,r t),Set.mem_range_self t⟩
  change z ∈ S
  exact closure_minimal hd' hs (TopologicalSpace.denseRange_denseSeq Z z)

/-- Uniform estimates in time after Lemma 3.20(c). The two series are
realized separately, and even the normalized difference is controlled
by an integrable common majorant before the frequency integral. -/
theorem nl_lam_c_time [T2Space T] (hm : StripMeasure μ) (K : CompactExhaustion T)
    (h : Input μ r Q.L f) (hQ : Q.χ = fun _ => 1) (hχ : Change χ b)
    (hL : 0 < L) (hL' : L ≤ Q.L) (hl : Continuous l)
    (hc : ∀ t, |l t-Q.L| ≤ Q.L/2) :
    ∃ (hp : ∀ t, 0 ≤ l t) (U V : T → ℝ → Jet E m),
      (∀ k, Continuous (fun t => U t k)) ∧ (∀ k, Continuous (fun t => V t k)) ∧
      (∀ t, Sums Q μ (r t) (h.meas t) (hp t) hχ (U t) (V t)) ∧
      (∀ t, IsGraph μ 0 (r t) Q.L (dX Q.L (U t) - dX (l t) (V t))) ∧
      (∀ᵐ k ∂μ, ∀ t, ‖(dX Q.L (U t) - dX (l t) (V t)) k‖ₑ * analytic (r t) k ≤
        ENNReal.ofReal (eta Q b l t) * ∑' j, modeBound Q L μ r f j k) ∧
      Bounds μ r (eta Q b l) (fun t => dX Q.L (U t) - dX (l t) (V t))
        (GraphScaleSeries.constant Q.α Q.c Q.w m L * timeMass μ 2 r Q.L f ^ 2 *
          (1+timeMass μ 2 r Q.L f)^m) := by
  have hp (t) : 0 ≤ l t := by linarith [(abs_le.mp (hc t)).1]
  have hu (t) : l t ≤ 2*Q.L := by linarith [(abs_le.mp (hc t)).2]
  obtain ⟨G,hG⟩ := series_path Q hm K h (l := fun _ => Q.L) (fun _ => Q.scale)
    continuous_const (fun _ => by linarith [Q.scale]) GraphScaleSeries.uncut
  obtain ⟨H,hH⟩ := series_path Q hm K h hp hl hu hχ
  let U (t : T) (k : ℝ) := G k t
  let V (t : T) (k : ℝ) := H k t
  have he := section_error Q hm h hQ hχ hL hL' hp hc (U := U) (V := V) hG hH
  let M (k : ℝ) := ∑' j, modeBound Q L μ r f j k
  have hm' : Measurable M := Measurable.tsum (modeBound_meas Q L μ r f)
  have ht := total_bound Q hm h hL
  have hM : (∫⁻ k, M k ∂μ) < ⊤ := by
    have := h.finite
    have := GraphScaleSeries.constant_finite Q.α Q.c Q.w m L
    exact ht.trans_lt (by finiteness)
  have hd (k) : Continuous fun t => (dX Q.L (U t) - dX (l t) (V t)) k := by
    simp only [Pi.sub_apply,dX,U,V]
    fun_prop
  have hs := simultaneous (M := M) (v := fun t => dX Q.L (U t) - dX (l t) (V t))
    ((ae_lt_top hm' hM.ne).mono fun _ hk => hk.ne) hd
    (a := eta Q b l) (by unfold eta; fun_prop) (r := r) (fun t => (he t).2.2)
  exact ⟨hp,U,V,fun k => (G k).continuous,fun k => (H k).continuous,
    fun t => (he t).1,fun t => (he t).2.1,hs,bounds (eta_nonneg Q hχ l) hm' ht hs⟩

end Gsqg.GraphTimeScale
