module

public import Gsqg.GraphContinuity

@[expose] public section

/-!
# Differences of the selected graph at a fixed frequency

For the late-time contraction the terminal vector, coefficients and branch
are fixed in each comparison. The initial trace still depends on the source.
We prove integrability of the trace pairing, subtract the two traces, and
then use uniqueness of the strong graph equation on the closed interval.
-/

noncomputable section
open Set Filter MeasureTheory
open Gsqg.Weighted (Front)
open Gsqg.GraphFront Gsqg.GraphContinuity

namespace Gsqg.LateLinear

variable {α a b s δ M : ℝ} {F : Front} {m : ℕ} (ha : 0 < α) (h1 : α < 1)
    (c : Coeff δ M a b) {N Z : ℝ → Space F m}

private theorem integrable_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] ℂ} {f : ℝ → E}
    (has : a ≤ s) (hc : ContinuousOn A (Icc a s)) (hf : IntegrableOn f (Ioc a s)) :
    IntervalIntegrable (fun t => A t (f t)) volume a s := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm := (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  have he : Continuous (fun p : (E →L[ℝ] ℂ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le has]
  refine Integrable.mono' (hf.norm.const_mul K)
    (he.comp_aestronglyMeasurable (hm.prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (A t).le_of_opNorm_le (hK t (Ioc_subset_Icc_self ht)) _

theorem pairing_integrable (hs : s ∈ Icc a b) (x : Space F m)
    (hN : IntervalIntegrable N volume a b) :
    IntervalIntegrable (fun t => form F m (auxiliary ha h1 c hs x t) (force c N t))
      volume a s := by
  have hforce : IntervalIntegrable (force c N) volume a b :=
    GraphExistence.source_integrable (hs.1.trans hs.2) c.contκ hN
  have hf := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.1.trans hs.2)).mp
    hforce).mono_set (Ioc_subset_Ioc le_rfl hs.2)
  have hc : ContinuousOn (fun t => form F m (auxiliary ha h1 c hs x t)) (Icc a s) :=
    (form F m).continuous.comp_continuousOn (auxiliary_solution ha h1 c hs x).cont
  exact integrable_apply hs.1 hc hf

theorem initial_sub (hs : s ∈ Icc a b) (x : Space F m)
    (hN : IntervalIntegrable N volume a b) (hZ : IntervalIntegrable Z volume a b) :
    initial ha h1 c N hs x - initial ha h1 c Z hs x = initial ha h1 c (N - Z) hs x := by
  let Y := auxiliary ha h1 c hs x
  have hd : (fun t => form F m (Y t) (force c (N - Z) t)) =
      fun t => form F m (Y t) (force c N t) - form F m (Y t) (force c Z t) := by
    funext t
    simp only [force, Pi.sub_apply, smul_sub, map_sub]
  unfold initial EvolutionContinuity.selectedInitial
  rw [hd, intervalIntegral.integral_sub (pairing_integrable ha h1 c hs x hN)
    (pairing_integrable ha h1 c hs x hZ), ← sub_smul, neg_sub_neg, neg_sub]

theorem forward_sub (hab : a ≤ b) (x y : Space F m)
    (hN : IntervalIntegrable N volume a b) (hZ : IntervalIntegrable Z volume a b) :
    EqOn (forward ha h1 c hN hab x - forward ha h1 c hZ hab y)
      (forward ha h1 c (hN.sub hZ) hab (x - y)) (Icc a b) := by
  have hs := left_mem_Icc.mpr hab
  obtain ⟨f,_,_,hu⟩ := GraphFront.exists_unique F m ha h1 c.positiveκ c.contκ c.contB
    (hN.sub hZ) hs (x - y)
  have hn := solve_graph ha h1 c hN hs x
  have hz := solve_graph ha h1 c hZ hs y
  have hd := solve_graph ha h1 c (hN.sub hZ) hs (x - y)
  unfold forward
  refine EqOn.trans (EqOn.symm (hu _ ?_)) (hu _ hd)
  refine ⟨hn.1.sub hz.1, ?_, ?_⟩
  · rw [Pi.sub_apply, hn.2.1, hz.2.1]
  filter_upwards [hn.2.2, hz.2.2] with t hn' hz'
  intro ht
  have h := (hn' ht).sub (hz' ht)
  rw [Pi.sub_apply, map_sub, smul_sub, ← add_sub_add_comm]
  exact h

/-- Subtraction commutes with all three branches, including both endpoints
of the observation interval and the unsplit threshold case. -/
theorem selector_sub (hs : s ∈ Icc a b) (x : Space F m) (P : Exceptional.Parameters) (k : ℝ)
    (hN : IntervalIntegrable N volume a b) (hZ : IntervalIntegrable Z volume a b) :
    EqOn (selector ha h1 c hN hs x P k - selector ha h1 c hZ hs x P k)
      (selector ha h1 c (hN.sub hZ) hs x P k) (Icc a b) := by
  have ht : branchTrace ha h1 c N hs x (P.branch k) - branchTrace ha h1 c Z hs x (P.branch k) =
      branchTrace ha h1 c (fun t => N t - Z t) hs x (P.branch k) := by
    cases P.branch k with
    | zeroInitial => simp [branchTrace]
    | terminalZero => exact initial_sub ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2)) x hN hZ
    | terminalEarly => exact initial_sub ha h1 c hs x hN hZ
  unfold selector
  rw [← ht]
  exact forward_sub ha h1 c _ _ _ hN hZ

end Gsqg.LateLinear
