module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Limits of fixed points in varying spaces (§5.11, Lemma 5.12)

The index `some n` denotes the nth datum, `none` the limit datum. Only the
images of the points in a common ambient space are compared across indices.
In particular neither the domains of the maps nor their norms need agree.
-/

open Filter Function Metric
open scoped NNReal Topology

namespace Gsqg.FixedPointLimit

section MetricSpaces

variable {X : Option ℕ → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [PseudoMetricSpace Y] {q K : ℝ≥0} {R : ℝ}

/-- The iterates track the fixed points at a rate independent of the datum.
Starting at the centre of a ball gives `R = δ` rather than its diameter. -/
theorem iterate_error {A : Type*} [MetricSpace A] {F : A → A} {j : A → Y}
    (hF : ContractingWith q F) (hj : LipschitzWith K j) {x z : A}
    (hz : IsFixedPt F z) (hx : dist z x ≤ R) (m : ℕ) :
    dist (j z) (j (F^[m] x)) ≤ (K : ℝ) * ((q : ℝ) ^ m * R) := by
  have h := (hF.toLipschitzWith.iterate m).dist_le_mul z x
  rw [(hz.iterate m).eq, NNReal.coe_pow] at h
  exact (hj.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hx (pow_nonneg q.coe_nonneg m))) K.coe_nonneg)

/-- A metric form of the fixed point limit lemma. The input sequence for
each application of `hcompat` lies in its own space `X (some n)`. -/
theorem tendsto_fixedPoints
    (j : ∀ i, X i → Y) (hj : ∀ i, LipschitzWith K (j i))
    (F : ∀ i, X i → X i) (hF : ∀ i, ContractingWith q (F i))
    (z x : ∀ i, X i) (hz : ∀ i, IsFixedPt (F i) (z i))
    (hx : ∀ i, dist (z i) (x i) ≤ R)
    (hstart : Tendsto (fun n : ℕ => j (some n) (x (some n))) atTop (𝓝 (j none (x none))))
    (hcompat : ∀ (u : ∀ n : ℕ, X (some n)) (v : X none),
      Tendsto (fun n => j (some n) (u n)) atTop (𝓝 (j none v)) →
      Tendsto (fun n => j (some n) (F (some n) (u n))) atTop (𝓝 (j none (F none v)))) :
    Tendsto (fun n : ℕ => j (some n) (z (some n))) atTop (𝓝 (j none (z none))) := by
  have hiter (m : ℕ) :
      Tendsto (fun n : ℕ => j (some n) ((F (some n))^[m] (x (some n)))) atTop
        (𝓝 (j none ((F none)^[m] (x none)))) := by
    induction m with
    | zero => exact hstart
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact hcompat (fun n => (F (some n))^[m] (x (some n))) _ ih
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one q.coe_nonneg
    (NNReal.coe_lt_one.mpr (hF none).1)
  have herr : Tendsto (fun m : ℕ => (K : ℝ) * ((q : ℝ) ^ m * R)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hpow.mul_const R).const_mul (K : ℝ)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨m, hm⟩ := (herr.eventually (gt_mem_nhds hthird)).exists
  have hnear (i : Option ℕ) :
      dist (j i (z i)) (j i ((F i)^[m] (x i))) < ε / 3 :=
    (iterate_error (hF i) (hj i) (hz i) (hx i) m).trans_lt hm
  filter_upwards [Metric.tendsto_nhds.mp (hiter m) (ε / 3) hthird] with n hn
  have hlim := hnear none
  rw [dist_comm] at hlim
  exact (dist_triangle4 (j (some n) (z (some n)))
    (j (some n) ((F (some n))^[m] (x (some n)))) (j none ((F none)^[m] (x none)))
    (j none (z none))).trans_lt (by linarith only [hnear (some n), hn, hlim])

end MetricSpaces

/-- The actual closed ball in the stronger norm of an individual datum. -/
abbrev Ball (E : Type*) [NormedAddCommGroup E] (δ : ℝ) :=
  ↥(Metric.closedBall (0 : E) δ)

section NormedSpaces

variable {E : Option ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
    {E₀ : Type*} [NormedAddCommGroup E₀] {K : ℝ≥0} {δ : ℝ}

/-- Lemma 5.12 (`st:abstract`). The inclusions
are written as additive maps `ι i`, so that a bound for the ambient norm
gives the same bound for differences. This direction does not require
completeness or injectivity once fixed points are given. -/
theorem st_abstract
    (ι : ∀ i, E i →+ E₀) (hι : ∀ i (u : E i), ‖ι i u‖ ≤ (K : ℝ) * ‖u‖)
    (F : ∀ i, Ball (E i) δ → Ball (E i) δ)
    (hF : ∀ i, ContractingWith (1 / 2) (F i))
    (z : ∀ i, Ball (E i) δ) (hz : ∀ i, IsFixedPt (F i) (z i))
    (hcompat : ∀ (u : ∀ n : ℕ, Ball (E (some n)) δ) (v : Ball (E none) δ),
      Tendsto (fun n => ι (some n) (u n)) atTop (𝓝 (ι none v)) →
      Tendsto (fun n => ι (some n) (F (some n) (u n))) atTop (𝓝 (ι none (F none v)))) :
    Tendsto (fun n : ℕ => ι (some n) (z (some n))) atTop (𝓝 (ι none (z none))) := by
  have hδ : 0 ≤ δ := Metric.nonempty_closedBall.mp ⟨_, (z none).property⟩
  let zeroPt : ∀ i, Ball (E i) δ := fun _ => ⟨0, Metric.mem_closedBall_self hδ⟩
  let j : ∀ i, Ball (E i) δ → E₀ := fun i u => ι i u
  have hj (i) : LipschitzWith K (j i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (ι i x.val) (ι i y.val) ≤ (K : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hι i _
  have hx (i) : dist (z i) (zeroPt i) ≤ δ := Metric.mem_closedBall.mp (z i).property
  refine tendsto_fixedPoints j hj F hF z zeroPt hz hx ?_ hcompat
  simp only [j, zeroPt, map_zero]
  exact tendsto_const_nhds

/-- In the Banach case the fixed points in Lemma 5.12 exist uniquely.
This version constructs the entire family, including its limiting member. -/
theorem exists_unique_fixedPoints_tendsto [∀ i, CompleteSpace (E i)] (hδ : 0 ≤ δ)
    (ι : ∀ i, E i →+ E₀) (hι : ∀ i (u : E i), ‖ι i u‖ ≤ (K : ℝ) * ‖u‖)
    (F : ∀ i, Ball (E i) δ → Ball (E i) δ)
    (hF : ∀ i, ContractingWith (1 / 2) (F i))
    (hcompat : ∀ (u : ∀ n : ℕ, Ball (E (some n)) δ) (v : Ball (E none) δ),
      Tendsto (fun n => ι (some n) (u n)) atTop (𝓝 (ι none v)) →
      Tendsto (fun n => ι (some n) (F (some n) (u n))) atTop (𝓝 (ι none (F none v)))) :
    ∃ z : ∀ i, Ball (E i) δ,
      (∀ i, IsFixedPt (F i) (z i)) ∧
      (∀ i (u : Ball (E i) δ), IsFixedPt (F i) u → u = z i) ∧
      Tendsto (fun n : ℕ => ι (some n) (z (some n))) atTop (𝓝 (ι none (z none))) := by
  let : ∀ i, Nonempty (Ball (E i) δ) := fun _ => ⟨⟨0, Metric.mem_closedBall_self hδ⟩⟩
  let : ∀ i, CompleteSpace (Ball (E i) δ) :=
    fun _ => IsClosed.completeSpace_coe (hs := Metric.isClosed_closedBall)
  let z := fun i => (hF i).fixedPoint (F i)
  have hz (i) : IsFixedPt (F i) (z i) := (hF i).fixedPoint_isFixedPt
  exact ⟨z, hz, fun i _ hu => (hF i).fixedPoint_unique hu, st_abstract ι hι F hF z hz hcompat⟩

end NormedSpaces

section FrequencyLimits

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D R : ℕ → Ω → ℝ} {M : Ω → ℝ} {C : ℝ}

/-- Step 3(c). The fixed cutoff frequency region is encoded by the measure
`μ` (a restriction of the mixed measure). For every subsequence of the
source errors, extract a further subsequence converging almost everywhere.
No finiteness of `μ` or uniform bound on `R` is needed. -/
theorem ae_subseq_of_L1
    (hR : ∀ n, Integrable (R n) μ) (hR₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ R n k)
    (hlim : Tendsto (fun n => ∫ k, R n k ∂μ) atTop (𝓝 0))
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᵐ k ∂μ, Tendsto (fun i => R (σ (τ i)) k) atTop (𝓝 0) := by
  have hnorm (n : ℕ) : eLpNorm (R n) 1 μ = ENNReal.ofReal (∫ k, R n k ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hR n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hR n)]
    apply congrArg ENNReal.ofReal
    apply integral_congr_ae
    filter_upwards [hR₀ n] with k hk
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg hk)
  have hmeas : TendstoInMeasure μ R atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    simpa only [sub_zero, hnorm, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  exact (hmeas.comp hσ).exists_seq_tendsto_ae

/-- Dominated convergence with an additional error tending to zero in
`L¹`. Here `D n k` is the time supremum of the norm of the output difference.
Clipping at the fixed majorant `M` avoids assuming the moving error `R n`
itself admits a common integrable majorant. -/
theorem tendsto_integral_varyingMajorant
    (hD : ∀ n, Integrable (D n) μ) (hD₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ D n k)
    (hM : Integrable M μ) (hM₀ : ∀ᵐ k ∂μ, 0 ≤ M k)
    (hR : ∀ n, Integrable (R n) μ) (hR₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ R n k)
    (hlim : Tendsto (fun n => ∫ k, R n k ∂μ) atTop (𝓝 0))
    (hC : 0 ≤ C) (hdom : ∀ n, ∀ᵐ k ∂μ, D n k ≤ M k + C * R n k)
    (hpoint : ∀ᵐ k ∂μ, Tendsto (fun n => D n k) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ k, D n k ∂μ) atTop (𝓝 0) := by
  let T := fun n k => min (D n k) (M k)
  have hT (n) : Integrable (T n) μ := (hD n).inf hM
  have hclip : Tendsto (fun n => ∫ k, T n k ∂μ) atTop (𝓝 0) := by
    have hbound (n) : ∀ᵐ k ∂μ, ‖T n k‖ ≤ M k := by
      filter_upwards [hD₀ n, hM₀] with k hd hm
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd hm)]
      exact min_le_right _ _
    have hpt : ∀ᵐ k ∂μ, Tendsto (fun n => T n k) atTop (𝓝 ((fun _ => (0 : ℝ)) k)) := by
      filter_upwards [hpoint, hM₀] with k hd hm
      simpa only [T, min_eq_left hm] using hd.min (tendsto_const_nhds (x := M k))
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence M
      (fun n => (hT n).aestronglyMeasurable) hM hbound hpt
  have hupper (n) :
      (∫ k, D n k ∂μ) ≤ (∫ k, T n k ∂μ) + C * (∫ k, R n k ∂μ) := by
    rw [← integral_const_mul, ← integral_add (hT n) ((hR n).const_mul C)]
    apply integral_mono_ae (hD n) ((hT n).add ((hR n).const_mul C))
    filter_upwards [hdom n, hR₀ n] with k hd hr
    change D n k ≤ min (D n k) (M k) + C * R n k
    rcases le_total (D n k) (M k) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg hC hr)
    · rwa [min_eq_right h]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => integral_nonneg_of_ae (hD₀ n)) hupper
  simpa only [mul_zero, add_zero] using hclip.add (hlim.const_mul C)

/-- Local frequency convergence in Step 3(c). For each fixed cutoff it
suffices that the single-frequency selection is sequentially continuous
where the source errors tend to zero. Exceptional frequencies are allowed
only on null sets of the actual measure, so atoms cannot be discarded. -/
theorem tendsto_integral_selection
    (hD : ∀ n, Integrable (D n) μ) (hD₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ D n k)
    (hM : Integrable M μ) (hM₀ : ∀ᵐ k ∂μ, 0 ≤ M k)
    (hR : ∀ n, Integrable (R n) μ) (hR₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ R n k)
    (hlim : Tendsto (fun n => ∫ k, R n k ∂μ) atTop (𝓝 0))
    (hC : 0 ≤ C) (hdom : ∀ n, ∀ᵐ k ∂μ, D n k ≤ M k + C * R n k)
    (hselect : ∀ᵐ k ∂μ, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      Tendsto (fun i => R (σ i) k) atTop (𝓝 0) →
      Tendsto (fun i => D (σ i) k) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ k, D n k ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨τ, hτ, ht⟩ := ae_subseq_of_L1 hR hR₀ hlim σ hσ
  have hστ := hσ.comp hτ.tendsto_atTop
  refine ⟨τ, tendsto_integral_varyingMajorant (D := D ∘ σ ∘ τ) (R := R ∘ σ ∘ τ)
    (fun i => hD _) (fun i => hD₀ _) hM hM₀ (fun i => hR _) (fun i => hR₀ _)
    (hlim.comp hστ) hC (fun i => hdom _) ?_⟩
  filter_upwards [hselect, ht] with k hk htk
  exact hk _ hστ htk

/-- Steps 2 and 3(c). For each tolerance first fix the frequency cutoff
using the uniform tail estimate, then pass to the limit on that region. -/
theorem tendsto_integral_of_local_and_tail
    {A : ℕ → Set Ω} {e : ℕ → ℝ}
    (hA : ∀ j, MeasurableSet (A j))
    (hD : ∀ n, Integrable (D n) μ) (hD₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ D n k)
    (hloc : ∀ j, Tendsto (fun n => ∫ k in A j, D n k ∂μ) atTop (𝓝 0))
    (htail : ∀ j n, (∫ k in (A j)ᶜ, D n k ∂μ) ≤ e j)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ k, D n k ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j, hj⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [(hloc j).eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae (hD₀ n)),
    ← integral_add_compl (hA j) (hD n)]
  exact (add_lt_add hn ((htail j n).trans_lt hj)).trans_eq (add_halves ε)

end FrequencyLimits

section MixedFrequencyLimits

open MeasureTheory Set
variable {μ : Measure ℝ} {ρ B : ℝ}

/-- Weighted Wiener control gives a tail bound for any real frequency
measure. In particular this uses the same cutoff for atoms and densities. -/
theorem exponential_tail {f : ℝ → ℝ} (hρ : 0 ≤ ρ)
    (hf : Integrable f μ) (h₀ : ∀ᵐ k ∂μ, 0 ≤ f k)
    (hw : Integrable (fun k => Real.exp (ρ * |k|) * f k) μ)
    (hB : (∫ k, Real.exp (ρ * |k|) * f k ∂μ) ≤ B) (r : ℝ) :
    (∫ k in (Icc (-r) r)ᶜ, f k ∂μ) ≤ B * Real.exp (-(ρ * r)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm, ← integral_const_mul]
  refine le_trans ?_ ((setIntegral_le_integral (s := (Icc (-r) r)ᶜ) hw ?_).trans hB)
  · refine integral_mono_ae (hf.integrableOn.const_mul _) hw.integrableOn ?_
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Icc (a := -r) (b := r)).compl,
      ae_restrict_of_ae h₀] with k hk hk₀
    have hrk : r ≤ |k| := le_of_not_gt fun h => hk (abs_le.mp h.le)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hrk hρ)) hk₀
  · filter_upwards [h₀] with k hk
    exact mul_nonneg (Real.exp_pos _).le hk

/-- The frequency passage in the last part of §5.11 Step 3(c). The source
error `R` need only tend to zero locally in L¹, and the coefficient `C`
may depend arbitrarily on the cutoff. The input from strip theory is the
weighted output bound (take `ρ = ρ₀/2`), the local estimates from the
linear selection, and its continuity for almost every frequency. -/
theorem tendsto_selected_frequencies
    {D R : ℕ → ℝ → ℝ} {M : ℝ → ℝ} {C : ℕ → ℝ} (hρ : 0 < ρ)
    (hD : ∀ n, Integrable (D n) μ) (hD₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ D n k)
    (hw : ∀ n, Integrable (fun k => Real.exp (ρ * |k|) * D n k) μ)
    (hB : ∀ n, (∫ k, Real.exp (ρ * |k|) * D n k ∂μ) ≤ B)
    (hM : ∀ j : ℕ, IntegrableOn M (Icc (-(j : ℝ)) j) μ) (hM₀ : ∀ᵐ k ∂μ, 0 ≤ M k)
    (hR : ∀ (j n : ℕ), IntegrableOn (R n) (Icc (-(j : ℝ)) j) μ)
    (hR₀ : ∀ n, ∀ᵐ k ∂μ, 0 ≤ R n k)
    (hlim : ∀ j : ℕ, Tendsto (fun n => ∫ k in Icc (-(j : ℝ)) j, R n k ∂μ) atTop (𝓝 0))
    (hC : ∀ j, 0 ≤ C j)
    (hdom : ∀ j n, ∀ᵐ k ∂μ.restrict (Icc (-(j : ℝ)) j),
      D n k ≤ C j * (M k + R n k))
    (hselect : ∀ᵐ k ∂μ, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      Tendsto (fun i => R (σ i) k) atTop (𝓝 0) →
      Tendsto (fun i => D (σ i) k) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ k, D n k ∂μ) atTop (𝓝 0) := by
  refine tendsto_integral_of_local_and_tail (A := fun j : ℕ => Icc (-(j : ℝ)) j)
    (e := fun j : ℕ => B * Real.exp (-(ρ * j))) (fun _ => measurableSet_Icc) hD hD₀ ?_
    (fun j n => exponential_tail hρ.le (hD n) (hD₀ n) (hw n) (hB n) j) ?_
  · intro j
    refine tendsto_integral_selection (fun n => (hD n).integrableOn)
      (fun n => ae_restrict_of_ae (hD₀ n)) ((hM j).const_mul (C j)) ?_
      (hR j) (fun n => ae_restrict_of_ae (hR₀ n)) (hlim j) (hC j) ?_
      (ae_restrict_of_ae hselect)
    · filter_upwards [ae_restrict_of_ae hM₀] with k hk
      exact mul_nonneg (hC j) hk
    · intro n
      filter_upwards [hdom j n] with k hk
      simpa only [mul_add] using hk
  · have ht : Tendsto (fun j : ℕ => ρ * j) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hρ
    simpa only [comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul B

end MixedFrequencyLimits
end Gsqg.FixedPointLimit
