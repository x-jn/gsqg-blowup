module

public import Gsqg.GraphTimeScaleSum

@[expose] public section

/-! The uniform Lemma 3.20(c) on almost everywhere defined input paths.
The change of representative uses one exceptional set for all times. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Gsqg.GraphTimeScale

variable {T X : Type*} [TopologicalSpace T] [SecondCountableTopology T]
  [NormedAddCommGroup X] {μ : Measure ℝ} {r l : T → ℝ}

/-- A representative with pointwise continuous paths and strongly
measurable slices, valid outside a single null set of frequencies. -/
theorem representative {u : T → ℝ → X}
    (hm : ∀ t, AEStronglyMeasurable (u t) μ)
    (hc : ∀ᵐ k ∂μ, Continuous (fun t => u t k)) :
    ∃ v : T → ℝ → X, (∀ t, StronglyMeasurable (v t)) ∧
      (∀ k, Continuous (fun t => v t k)) ∧ (∀ᵐ k ∂μ, ∀ t, u t k = v t k) := by
  classical
  rcases isEmpty_or_nonempty T with hT|hT
  · exact ⟨u,fun t => isEmptyElim t,fun _ =>
      continuous_iff_continuousAt.mpr fun t => isEmptyElim t,ae_of_all _ fun _ _ => rfl⟩
  let d := TopologicalSpace.denseSeq T
  have he := ae_all_iff.mpr fun i => (hm (d i)).ae_eq_mk
  obtain ⟨s,hs,hsm,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp (hc.and he))
  let v (t : T) := sᶜ.indicator (u t)
  have good (k) (hk : k ∉ s) := not_not.mp (mt (@hs k) hk)
  have hv (k : ℝ) : Continuous fun t => v t k := by
    by_cases h : k ∈ s
    · simpa only [v,indicator_of_notMem (show k ∉ sᶜ by simpa)] using
        (continuous_const : Continuous fun _ : T => (0:X))
    · simpa only [v,indicator_of_mem (show k ∈ sᶜ from h)] using (good k h).1
  have hsm' (i : ℕ) : StronglyMeasurable (v (d i)) := by
    have e : v (d i) = sᶜ.indicator ((hm (d i)).mk _) := by
      funext k
      unfold v
      by_cases h : k ∈ sᶜ
      · rw [indicator_of_mem h,indicator_of_mem h]
        exact (good k h).2 i
      · rw [indicator_of_notMem h,indicator_of_notMem h]
    rw [e]
    exact (hm (d i)).stronglyMeasurable_mk.indicator hsm.compl
  refine ⟨v,?_,hv,?_⟩
  · intro t
    obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (TopologicalSpace.denseRange_denseSeq T t)
    have hm' (i : ℕ) : StronglyMeasurable (v (a i)) := by
      obtain ⟨j,hj⟩ := ha i
      rw [← hj]
      exact hsm' j
    exact stronglyMeasurable_of_tendsto atTop hm' <|
      tendsto_pi_nhds.mpr fun k => ((hv k).tendsto t).comp ht
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with k hk
    exact fun t => (indicator_of_mem (show k ∈ sᶜ from hk) _).symm

omit [TopologicalSpace T] [SecondCountableTopology T] in
theorem timeMass_congr {u v : T → ℝ → X} (he : ∀ᵐ k ∂μ, ∀ t, u t k = v t k)
    (i : ℕ) (r : T → ℝ) (L : ℝ) : timeMass μ i r L u = timeMass μ i r L v := by
  apply lintegral_congr_ae
  filter_upwards [he] with k hk
  simp only [high,hk]

open GraphScaleSeries (Change)
open AnalyticGraph (IsGraph dX)
open VerticalJet (Jet)
open GraphScaleSum (Sums)
open StarProduct (synth)
variable [T2Space T] {m : ℕ} {E : Set ℝ} [CompactSpace E] [SigmaFinite μ]
  {f : T → ℝ → Jet E (m+1)} {b L : ℝ} {χ : ℝ → ℝ} (Q : GraphTameHigh.Profile E (m+1))

theorem nl_lam_c_time_graph (hm : GraphFrequency.StripMeasure μ) (K : CompactExhaustion T)
    (hr : ∀ t, 0 ≤ r t) (hf : ∀ t, AEStronglyMeasurable (f t) μ)
    (ht : ∀ᵐ k ∂μ, Continuous (fun t => f t k))
    (hs : small μ r Q.L f ≤ 1/64) (hF : timeMass μ 2 r Q.L f < ⊤)
    (hQ : Q.χ = fun _ => 1) (hχ : Change χ b)
    (hL : 0 < L) (hL' : L ≤ Q.L) (hl : Continuous l)
    (hc : ∀ t, |l t-Q.L| ≤ Q.L/2) :
    ∃ (v : T → ℝ → Jet E (m+1)) (h : Input μ r Q.L v)
      (hp : ∀ t, 0 ≤ l t) (U V : T → ℝ → Jet E m),
      (∀ᵐ k ∂μ, ∀ t, f t k = v t k) ∧ (∀ t, synth μ (f t) = synth μ (v t)) ∧
      (∀ k, Continuous (fun t => U t k)) ∧ (∀ k, Continuous (fun t => V t k)) ∧
      (∀ t, Sums Q μ (r t) (h.meas t) (hp t) hχ (U t) (V t)) ∧
      (∀ t, IsGraph μ 0 (r t) Q.L (dX Q.L (U t) - dX (l t) (V t))) ∧
      Bounds μ r (eta Q b l) (fun t => dX Q.L (U t) - dX (l t) (V t))
        (GraphScaleSeries.constant Q.α Q.c Q.w m L * timeMass μ 2 r Q.L f ^ 2 *
          (1+timeMass μ 2 r Q.L f)^m) := by
  obtain ⟨v,hv,hp,he⟩ := representative hf ht
  have e : small μ r Q.L f = small μ r Q.L v := by
    apply lintegral_congr_ae
    filter_upwards [he] with k hk
    simp only [low,GraphTameHigh.weight,hk]
  have h := timeMass_congr he 2 r Q.L
  have hi : Input μ r Q.L v := ⟨hr,hv,hp,e ▸ hs,h ▸ hF⟩
  obtain ⟨hu,U,V,hU,hV,hS,hI,_,hb⟩ := nl_lam_c_time Q hm K hi hQ hχ hL hL' hl hc
  refine ⟨v,hi,hu,U,V,he,?_,hU,hV,hS,hI,by rwa [h]⟩
  intro t
  funext x
  apply integral_congr_ae
  filter_upwards [he] with k hk
  rw [hk]

end Gsqg.GraphTimeScale
