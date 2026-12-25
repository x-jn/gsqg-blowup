module

public import Gsqg.EvolutionHigh

@[expose] public section

/-!
# Variation of constants for time-dependent generators

In the high-frequency argument of Lemma 5.7 the propagator depends on
both times separately. We first differentiate in its second argument.
This gives the Duhamel formula for absolutely continuous solutions and
Bochner integrable forcing, with no differentiability of the source.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
open Gsqg.GraphAC (Propagator)

namespace Gsqg.GraphDuhamel

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b u s : ℝ} {Φ : ℝ → ℝ → E →L[ℝ] E}

omit [CompleteSpace E] in
private theorem inverse_mul (h : Propagator A a b Φ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) : Φ s u * Φ u s = 1 := by
  change (Φ s u).comp (Φ u s) = ContinuousLinearMap.id ℝ E
  rw [← h.cocycle hs hu hs, h.initial s hs]

private def unit (h : Propagator A a b Φ)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) : (E →L[ℝ] E)ˣ :=
  ⟨Φ s u, Φ u s, inverse_mul h hs hu, inverse_mul h hu hs⟩

/-- Second-time derivative of Φ, with the operator A acting on the right. -/
theorem backward (h : Propagator A a b Φ) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    HasDerivWithinAt (Φ s) (-((Φ s u).comp (A u))) (Icc a b) u := by
  have hD : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (Φ s u) (Φ s u)) (Φ u s) :=
    hasFDerivAt_ringInverse (unit h hu hs)
  have hv : HasDerivWithinAt (fun r => Φ r s) (A u * Φ u s) (Icc a b) u := h.deriv s hs u hu
  have hd := hD.comp_hasDerivWithinAt u hv
  have he (t : ℝ) (ht : t ∈ Icc a b) : Φ s t = (Ring.inverse ∘ fun r => Φ r s) t :=
    (Ring.inverse_unit (unit h ht hs)).symm
  refine (hd.congr_of_mem he hu).congr_deriv ?_
  change -(Φ s u * (A u * Φ u s) * Φ s u) = -(Φ s u * A u)
  rw [mul_assoc, mul_assoc, inverse_mul h hu hs, mul_one]

theorem backward_continuous (h : Propagator A a b Φ) (hs : s ∈ Icc a b) :
    ContinuousOn (Φ s) (Icc a b) :=
  fun _ hu => (backward h hs hu).continuousWithinAt

theorem backward_ac (h : Propagator A a b Φ) (hs : s ∈ Icc a b) :
    AbsolutelyContinuousOnInterval (Φ s) a b := by
  have hd : DifferentiableOn ℝ (Φ s) (Icc a b) :=
    fun t ht => (backward h hs ht).differentiableWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn.clm_comp h.continuous).neg
  have hab := hs.1.trans hs.2
  have hl : LipschitzOnWith C.toNNReal (Φ s) (Icc a b) := by
    rcases hab.eq_or_lt with heq|hlt
    · rw [heq,Icc_self]
      intro t ht r hr
      rw [mem_singleton_iff.mp ht,mem_singleton_iff.mp hr]
      simp
    apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hd
    intro t ht
    rw [(backward h hs ht).derivWithin (uniqueDiffOn_Icc hlt t ht)]
    exact NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal _))
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

variable {X g : ℝ → E} {x : E}

omit [CompleteSpace E] in
private theorem ac_apply {P : ℝ → E →L[ℝ] E}
    (hp : AbsolutelyContinuousOnInterval P a b) (hx : AbsolutelyContinuousOnInterval X a b) :
    AbsolutelyContinuousOnInterval (fun t => P t (X t)) a b := by
  have h : AbsolutelyContinuousOnInterval (fun t => (P t,X t)) a b := by
    apply squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (fun u => ?_)
      (by simpa using Tendsto.add hp hx)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => max_le
      (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  have he : ContDiff ℝ 1 (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    contDiff_fst.clm_apply contDiff_snd
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn h.continuousOn)
    he.locallyLipschitz.locallyLipschitzOn
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) h

/-- The integrand on each row is Bochner integrable, including for
unbounded integrable inputs. -/
theorem integrable (h : Propagator A a b Φ) (hs : s ∈ Icc a b)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => Φ s t (g t)) volume a b := by
  have hab := hs.1.trans hs.2
  have hc := backward_continuous h hs
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have he : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  have hm := (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  refine Integrable.mono' (hg.norm.const_mul K)
    (he.comp_aestronglyMeasurable (hm.prodMk hg.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (Φ s t).le_of_opNorm_le (hK t (Ioc_subset_Icc_self ht)) _

/-- Variation of constants for (ev:eq). The order of s and u is unrestricted. -/
theorem duhamel (h : Propagator A a b Φ) (hu : u ∈ Icc a b) (hs : s ∈ Icc a b)
    (hg : IntervalIntegrable g volume a b) (hX : GraphExistence.Solves A g a b u x X) :
    X s = Φ s u x + ∫ t in u..s, Φ s t (g t) := by
  have hy : GraphExistence.Solves (fun _ => 0) (fun t => Φ s t (g t)) a b u (Φ s u x)
      (fun t => Φ s t (X t)) := by
    refine ⟨ac_apply (backward_ac h hs) hX.1,by simp only [hX.2.1],?_⟩
    filter_upwards [hX.2.2,Measure.ae_ne volume a,Measure.ae_ne volume b] with t hd ha hb ht
    have dv := (backward h hs ht).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_ne ht.1 ha.symm) (lt_of_le_of_ne ht.2 hb))
    exact (dv.clm_apply (hd ht)).congr_deriv (by simp [map_add])
  have he := (GraphExistence.solves_iff_mild continuousOn_const (integrable h hs hg) hu).mp hy
  simpa [h.initial s hs] using he.2 s hs

end General

section Weighted
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b u s t k m M D : ℝ} {Φ : ℝ → ℝ → E →L[ℝ] E}
    {ρ : ℝ → ℝ} {g : ℝ → E}

/-- Direct integration of the analytic-radius gain in (st:abs). -/
theorem exp_gain (u t k : ℝ) (hm : 0 < m) :
    (∫ r in u..t, k * Real.exp (m * (r-t) * k)) ≤ 1/m := by
  have hi : IntervalIntegrable (fun r => k * Real.exp (m * (r-t) * k)) volume u t :=
    (by fun_prop : Continuous (fun r : ℝ => k * Real.exp (m * (r-t) * k))).intervalIntegrable _ _
  have hd (r : ℝ) : HasDerivAt (fun y => Real.exp (m * (y-t) * k) / m)
      (k * Real.exp (m * (r-t) * k)) r := by
    have h := (((((hasDerivAt_id' r).sub_const t).const_mul m).mul_const k).exp).div_const m
    exact h.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi]
  simp only [sub_self, mul_zero, zero_mul, Real.exp_zero]
  exact sub_le_self _ (by positivity)

/-- A portion of the Duhamel integral with a single slope. The upper
endpoint t may be earlier than the observation time s. -/
theorem weighted_piece (h : Propagator A a b Φ) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc u b) (hg : IntervalIntegrable g volume a b)
    (hk : 0 ≤ k) (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hP : ∀ r ∈ Icc u t, ‖Φ s r‖ ≤ D)
    (hρ : ∀ r ∈ Icc u t, m * (t-r) ≤ ρ r - ρ s)
    (hf : ∀ r ∈ Icc u t, Real.exp (ρ r * k) * ‖g r‖ ≤ M * k) :
    Real.exp (ρ s * k) * ‖∫ r in u..t, Φ s r (g r)‖ ≤ D * M * (1/m) := by
  have hti := Icc_subset_Icc_left hu.1 ht
  have hi := (integrable h hs hg).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hti))
  have hc : Continuous (fun r => D * M * (k * Real.exp (m * (r-t) * k))) := by fun_prop
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1)
    (Real.exp_pos (ρ s*k)).le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have hle (r : ℝ) (hr : r ∈ Icc u t) :
      Real.exp (ρ s * k) * ‖Φ s r (g r)‖ ≤ D * M * (k * Real.exp (m * (r-t) * k)) := by
    have he : Real.exp (ρ s*k) ≤ Real.exp (ρ r*k) * Real.exp (m*(r-t)*k) := by
      rw [← Real.exp_add,Real.exp_le_exp,← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hρ r hr]) hk
    calc
      _ ≤ (Real.exp (ρ r*k) * Real.exp (m*(r-t)*k)) * (D * ‖g r‖) :=
        mul_le_mul he ((Φ s r).le_of_opNorm_le (hP r hr) _) (norm_nonneg _) (by positivity)
      _ = D * Real.exp (m*(r-t)*k) * (Real.exp (ρ r*k) * ‖g r‖) := by ring
      _ ≤ D * Real.exp (m*(r-t)*k) * (M*k) :=
        mul_le_mul_of_nonneg_left (hf r hr) (by positivity)
      _ = _ := by ring
  refine (intervalIntegral.integral_mono_on ht.1 (hi.norm.const_mul _)
    (hc.intervalIntegrable _ _) hle).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (exp_gain u t k hm) (by positivity)

end Weighted

section Split
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b e k m n M C D : ℝ} {Φ : ℝ → ℝ → E →L[ℝ] E}
    {ρ R : ℝ → ℝ} {g X : ℝ → E}

/-- Split at sₑ, applying the smaller late-time propagator bound only to
the integral over J. The coefficient R may depend on the observation time. -/
theorem split_estimate (h : Propagator A a b Φ) (he : e ∈ Icc a b)
    (hg : IntervalIntegrable g volume a b) (hX : GraphExistence.Solves A g a b a 0 X)
    (hk : 0 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hM : 0 ≤ M) (hR : ∀ s ∈ Icc e b, 0 ≤ R s) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hI : ∀ u ∈ Icc a b, ∀ s ∈ Icc u b, ‖Φ s u‖ ≤ D)
    (hJ : ∀ u ∈ Icc e b, ∀ s ∈ Icc u b, ‖Φ s u‖ ≤ C)
    (hρI : ∀ t ∈ Icc a e, ∀ r ∈ Icc a t, m * (t-r) ≤ ρ r - ρ t)
    (hρJ : ∀ t ∈ Icc e b, ∀ r ∈ Icc e t, n * (t-r) ≤ ρ r - ρ t)
    (hgI : ∀ r ∈ Icc a e, Real.exp (ρ r * k) * ‖g r‖ ≤ M * k)
    (hgJ : ∀ s ∈ Icc e b, ∀ r ∈ Icc e s, Real.exp (ρ r * k) * ‖g r‖ ≤ R s * k) :
    (∀ s ∈ Icc a e, Real.exp (ρ s*k) * ‖X s‖ ≤ D*M*(1/m)) ∧
    (∀ s ∈ Icc e b, Real.exp (ρ s*k) * ‖X s‖ ≤ D*M*(1/m) + C*R s*(1/n)) := by
  have ha := left_mem_Icc.mpr (he.1.trans he.2)
  have heq (s : ℝ) (hs : s ∈ Icc a b) : X s = ∫ t in a..s, Φ s t (g t) := by
    simpa using duhamel h ha hs hg hX
  constructor
  · intro s hs
    have hs' := Icc_subset_Icc_right he.2 hs
    rw [heq s hs']
    exact weighted_piece h hs' ha hs' hg hk hm hM hD
      (fun r hr => hI r (Icc_subset_Icc_right hs'.2 hr) s ⟨hr.2,hs'.2⟩)
      (hρI s hs) (fun r hr => hgI r (Icc_subset_Icc_right hs.2 hr))
  · intro s hs
    have hs' := Icc_subset_Icc_left he.1 hs
    have hi := integrable h hs' hg
    have hρ : ρ s ≤ ρ e := by
      linarith [hρJ s hs e (left_mem_Icc.mpr hs.1), mul_nonneg hn.le (sub_nonneg.mpr hs.1)]
    have hpiece₁ := weighted_piece h hs' ha he hg hk hm hM hD
      (fun r hr => hI r (Icc_subset_Icc_right he.2 hr) s ⟨hr.2.trans hs.1,hs.2⟩)
      (fun r hr => (hρI e (right_mem_Icc.mpr he.1) r hr).trans (sub_le_sub_left hρ _)) hgI
    have hpiece₂ := weighted_piece h hs' he hs hg hk hn (hR s hs) hC
      (fun r hr => hJ r (Icc_subset_Icc_right hs.2 hr) s ⟨hr.2,hs.2⟩)
      (hρJ s hs) (hgJ s hs)
    rw [heq s hs', ← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc he)))
      (hi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc he) (Icc_subset_uIcc hs')))]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add hpiece₁ hpiece₂

end Split


section Source
open scoped Gsqg.GraphFront
open Gsqg.Weighted (Front Pair both)
open Gsqg.VerticalJet (Jet)
open Gsqg.GraphEnergy (iota iota_norm source)
open Gsqg.GraphFront (phi)
open Gsqg.GraphBounds (weightedNorm)
variable {F : Front} {m : ℕ} {k l d W r : ℝ}

theorem iota_le (N : Jet (both F) m) : ‖iota F m N‖ ≤ ‖N‖ := by
  have h : Real.sqrt 2 * ‖iota F m N‖ ≤ Real.sqrt 2 * ‖N‖ := by
    rw [← iota_norm,GraphEnergy.norm_embed]
    exact GraphEnergy.norm_le F m N
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt 2)).mp h

theorem iota_le_weighted (N : Jet (both F) m) : ‖iota F m N‖ ≤ weightedNorm (phi F) N := by
  rw [iota_norm]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))

private theorem early_factor {x y z : ℝ}
    (hk : 1 ≤ k) (hl : 0 ≤ l) (hd : 1 ≤ d) (hld : l ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ x + y)
    (hw : Real.exp r * (x + l*k*y) ≤ W) :
    Real.exp r * (l*k*z) ≤ d*W*k := by
  have hdk := one_le_mul_of_one_le_of_one_le hd hk
  have hk' := zero_le_one.trans hk
  calc
    _ ≤ Real.exp r * (l*k*(x+y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity)) (Real.exp_pos _).le
    _ ≤ Real.exp r * (d*k*(x+l*k*y)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [mul_add,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hld hk') hx)
        (le_mul_of_one_le_left (by positivity) hdk)
    _ = d*k*(Real.exp r * (x+l*k*y)) := by ring
    _ ≤ d*k*W := mul_le_mul_of_nonneg_left hw (zero_le_one.trans hdk)
    _ = _ := by ring

theorem source_norm {κ : ℝ → ℝ} {N : ℝ → Jet (both F) m} {u : ℝ} (hk : 0 ≤ κ u) :
    ‖source F m κ N u‖ = κ u * ‖iota F m (N u)‖ := by
  rw [source,norm_smul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk]

/-- Early-time source with the full λk cost already attached to its constant part. -/
theorem source_early {N Z : Jet (both F) m}
    (hk : 1 ≤ k) (hl : 0 ≤ l) (hd : 1 ≤ d) (hld : l ≤ d)
    (hw : Real.exp r * (‖N‖ + l*k*‖Z‖) ≤ W) :
    Real.exp r * (l*k*‖iota F m (N + Z)‖) ≤ d*W*k :=
  early_factor hk hl hd hld (norm_nonneg _) (norm_nonneg _)
    ((iota_le _).trans (norm_add_le _ _)) hw

/-- On J the first source is estimated in the weighted L² norm. -/
theorem source_late {N Z : Jet (both F) m}
    (hk : 0 ≤ k) (hld : l ≤ d) (hl : 0 ≤ l)
    (hw : Real.exp r * (weightedNorm (phi F) N + ‖Z‖) ≤ W) :
    Real.exp r * (l*k*‖iota F m (N + Z)‖) ≤ d*W*k := by
  have hu : ‖iota F m (N + Z)‖ ≤ weightedNorm (phi F) N + ‖Z‖ := by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (iota_le_weighted _) (iota_le _))
  have hd := hl.trans hld
  calc
    _ ≤ Real.exp r * (d*k*(weightedNorm (phi F) N + ‖Z‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right hld hk) hu (norm_nonneg _) (by positivity))
        (Real.exp_pos _).le
    _ = d*k*(Real.exp r * (weightedNorm (phi F) N + ‖Z‖)) := by ring
    _ ≤ d*k*W := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

end Source

section Graph
open scoped Gsqg.GraphFront
open Gsqg.Weighted (Front Pair both)
open Gsqg.VerticalJet (Jet)
open Gsqg.GraphEnergy (iota iota_norm source generator)
open Gsqg.GraphFront (phi)
open Gsqg.GraphBounds (weightedNorm)

variable {F : Front} {α a e k ρ₀ S Q CΛ C W V r₀ : ℝ} {hα : 0 < α} {h1 : α < 1}
    {lam B ρ w w₂ : ℝ → ℝ} {f N Z : ℝ → Jet (both F) 1}
    {Φ : ℝ → ℝ → Pair F →L[ℝ] Pair F}

/-- High-frequency energy estimate in Lemma 5.7. N is the varying profile N′,
and Z can be any jet with the stated bounds. For the vertically constant
profile N⁰ its jet norm is just the absolute value. W stands for ωₑ a_I
and V for the late-time energy coefficient a. -/
theorem st_lin_high
    (h : Propagator (fun t => generator F hα h1 (lam t*k) (B t)) a 0 Φ)
    (he : e ∈ Icc a 0) (hk : 7/2 ≤ k) (hQ : 0 < Q) (hD : 1 ≤ Q ^ CΛ)
    (hC : 0 ≤ C) (hρ₀ : 0 < ρ₀) (hS : 0 < S)
    (hl : ContinuousOn lam (Icc a 0)) (hp : ∀ r ∈ Icc a 0, 0 < lam r)
    (hB : ∀ r ∈ Icc a 0, 0 ≤ B r)
    (hlI : ∀ r ∈ Icc a e, lam r ≤ Q ^ CΛ)
    (hlJ : ∀ r ∈ Icc e 0, lam r ≤ 32*ρ₀)
    (hI : ∀ u ∈ Icc a 0, ∀ s ∈ Icc u 0, ‖Φ s u‖ ≤ Q ^ CΛ)
    (hJ : ∀ u ∈ Icc e 0, ∀ s ∈ Icc u 0, ‖Φ s u‖ ≤ C)
    (hρI : ∀ t ∈ Icc a e, ∀ r ∈ Icc a t, ρ₀/(4*Q^2) * (t-r) ≤ ρ r - ρ t)
    (hρJ : ∀ t ∈ Icc e 0, ∀ r ∈ Icc e t, ρ₀/(4*S) * (t-r) ≤ ρ r - ρ t)
    (hW : 0 ≤ W) (hV : 0 ≤ V) (hr₀ : 0 ≤ r₀)
    (hw : ∀ t ∈ Icc e 0, 0 ≤ w t)
    (hw₂ : ∀ t ∈ Icc e 0, ∀ r ∈ Icc e t, w₂ r ≤ 4*r₀*w t)
    (hN : IntervalIntegrable (N + Z) volume a 0)
    (hNI : ∀ r ∈ Icc a e, Real.exp (ρ r*k) * (‖N r‖ + lam r*k*‖Z r‖) ≤ W)
    (hNJ : ∀ r ∈ Icc e 0,
      Real.exp (ρ r*k) * (weightedNorm (phi F) (N r) + ‖Z r‖) ≤ w₂ r * V)
    (hf : GraphFront.Solution F 1 hα h1 (fun t => lam t*k) B (N + Z) a 0 a 0 f) :
    let P := Q ^ CΛ * (Q ^ CΛ * W) * (4*Q^2/ρ₀)
    (∀ s ∈ Icc a e, Real.exp (ρ s*k) * weightedNorm (phi F) (f s) ≤ Real.sqrt 2 * P) ∧
    (∀ s ∈ Icc e 0, Real.exp (ρ s*k) * weightedNorm (phi F) (f s) ≤
      Real.sqrt 2 * (P + 128*C*S*(4*r₀*w s*V))) := by
  have hk' : 0 < k := by linarith
  have hk₁ : 1 ≤ k := by linarith
  have hκ (t : ℝ) (ht : t ∈ Icc a 0) : 0 < lam t*k := mul_pos (hp t ht) hk'
  have hX := GraphEnergy.to_energy hκ hB hf
  rw [map_zero] at hX
  have hg := GraphEnergy.source_integrable (he.1.trans he.2)
    (hl.mul (continuousOn_const (c := k))) hN
  have hR (s : ℝ) (hs : s ∈ Icc e 0) : 0 ≤ 32*ρ₀*(4*r₀*w s*V) := by
    have := hw s hs
    positivity
  have hsrcI (r : ℝ) (hr : r ∈ Icc a e) :
      Real.exp (ρ r*k) * ‖source F 1 (fun t => lam t*k) (N+Z) r‖ ≤ Q ^ CΛ * W * k := by
    have hr' := Icc_subset_Icc_right he.2 hr
    rw [source_norm (κ := fun t => lam t*k) (u := r) (N := N + Z) (hκ r hr').le]
    exact source_early hk₁ (hp r hr').le hD (hlI r hr) (hNI r hr)
  have hsrcJ (s : ℝ) (hs : s ∈ Icc e 0) (r : ℝ) (hr : r ∈ Icc e s) :
      Real.exp (ρ r*k) * ‖source F 1 (fun t => lam t*k) (N+Z) r‖ ≤
        32*ρ₀*(4*r₀*w s*V)*k := by
    have hr' := Icc_subset_Icc_right hs.2 hr
    have hr'' := Icc_subset_Icc_left he.1 hr'
    rw [source_norm (κ := fun t => lam t*k) (u := r) (N := N + Z) (hκ r hr'').le]
    exact source_late hk'.le (hlJ r hr') (hp r hr'').le
      ((hNJ r hr').trans (mul_le_mul_of_nonneg_right (hw₂ s hs r hr) hV))
  have est := split_estimate (ρ := ρ) (k := k) (R := fun s => 32*ρ₀*(4*r₀*w s*V)) h he hg hX hk'.le (by positivity : 0 < ρ₀/(4*Q^2))
    (by positivity : 0 < ρ₀/(4*S)) (mul_nonneg (zero_le_one.trans hD) hW)
    hR (zero_le_one.trans hD) hC hI hJ hρI hρJ hsrcI hsrcJ
  simp only [one_div,inv_div] at est
  dsimp only
  constructor
  · intro s hs
    rw [iota_norm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (est.1 s hs) (Real.sqrt_nonneg _)
  · intro s hs
    rw [iota_norm,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (est.2 s hs).trans ?_
    apply le_of_eq
    congr 1
    field_simp
    ring

/-- Embed the scalar input N⁰ as a constant vertical jet on both faces. -/
def constant (F : Front) : ℂ →L[ℂ] Jet (both F) 1 :=
  ContinuousLinearMap.toSpanSingleton ℂ
    (VerticalJet.ofContDiffOn (both F) 1 (GraphFront.unique_diff F)
      (fun _ => 1) contDiffOn_const)

theorem constant_value (z : ℂ) (y : both F) :
    VerticalJet.coord (both F) 1 0 (constant F z) y = z := by
  change VerticalJet.coord (both F) 1 0 (z •
    VerticalJet.ofContDiffOn (both F) 1 (GraphFront.unique_diff F)
      (fun _ => 1) contDiffOn_const) y = z
  simp [iteratedDerivWithin_const]

theorem constant_norm (z : ℂ) : ‖constant F z‖ = ‖z‖ := by
  have hd : VerticalJet.coord (both F) 1 1 (constant F z) = 0 := by
    ext y : 1
    change VerticalJet.coord (both F) 1 1 (z •
      VerticalJet.ofContDiffOn (both F) 1 (GraphFront.unique_diff F)
        (fun _ => 1) contDiffOn_const) y = 0
    simp [iteratedDerivWithin_const]
  rw [VerticalJet.norm_eq_sum, Fin.sum_univ_two, hd, norm_zero,add_zero]
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun y =>
      le_of_eq (congrArg norm (constant_value z y))
  · obtain ⟨y⟩ := (inferInstance : Nonempty (both F))
    simpa only [constant_value] using
      (VerticalJet.coord (both F) 1 0 (constant F z)).norm_coe_le_norm y

theorem source_input {z : ℝ → ℂ} (hN : IntervalIntegrable N volume a 0)
    (hz : IntervalIntegrable z volume a 0) :
    IntervalIntegrable (N + (fun t => constant F (z t))) volume a 0 :=
  hN.add ⟨(constant F).integrable_comp hz.1,(constant F).integrable_comp hz.2⟩


/-- Connect the actual high-frequency propagator from (ev:E) to the
estimate for fᵛ in (st:lin), with a scalar N⁰ and jet N′. -/
theorem high_branch (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hthin : CriticalBand.Thin α F) :
    ∃ C ≥ 1, ∀ {a e Q CΛ k ρ₀ S W V r₀ : ℝ} {lam B ρ w w₂ : ℝ → ℝ}
      {N f : ℝ → Jet (both F) 1} {z : ℝ → ℂ} {K L : ℝ≥0},
      a < 0 → e ∈ Icc a 0 → C ≤ Q → 3 ≤ CΛ → 7/2 ≤ k →
      3/4 * CriticalWindow.critical hα h1 hthin 0 ≤ lam 0 →
      lam 0 = 16*ρ₀ → Q ^ (-(1/2:ℝ)) ≤ lam 0 → 0 < S →
      (∀ t ∈ Icc a 0, 0 ≤ B t) →
      LipschitzOnWith K lam (Icc a 0) → LipschitzOnWith L B (Icc a 0) →
      AntitoneOn lam (Icc a 0) → AntitoneOn B (Icc a 0) →
      (∀ᵐ t ∂volume.restrict (Ioo a 0),
        lam t + B t + |deriv lam t| + |deriv B t| ≤ Q ^ CΛ ∧ 1/Q^3 ≤ -deriv B t) →
      (∀ t ∈ Icc e 0, |lam t - lam 0| + B t ≤ Q ^ (-(1/2:ℝ))) →
      (∀ t ∈ Icc a e, ∀ r ∈ Icc a t, ρ₀/(4*Q^2) * (t-r) ≤ ρ r - ρ t) →
      (∀ t ∈ Icc e 0, ∀ r ∈ Icc e t, ρ₀/(4*S) * (t-r) ≤ ρ r - ρ t) →
      0 ≤ W → 0 ≤ V → 0 ≤ r₀ → (∀ t ∈ Icc e 0, 0 ≤ w t) →
      (∀ t ∈ Icc e 0, ∀ r ∈ Icc e t, w₂ r ≤ 4*r₀*w t) →
      IntervalIntegrable N volume a 0 → IntervalIntegrable z volume a 0 →
      (∀ r ∈ Icc a e, Real.exp (ρ r*k) * (‖N r‖ + lam r*k*‖z r‖) ≤ W) →
      (∀ r ∈ Icc e 0,
        Real.exp (ρ r*k) * (weightedNorm (phi F) (N r) + ‖z r‖) ≤ w₂ r * V) →
      GraphFront.Solution F 1 hα h1 (fun t => lam t*k) B
        (N + (fun t => constant F (z t))) a 0 a 0 f →
      let P := Q ^ CΛ * (Q ^ CΛ * W) * (4*Q^2/ρ₀)
      (∀ s ∈ Icc a e, Real.exp (ρ s*k) * weightedNorm (phi F) (f s) ≤ Real.sqrt 2 * P) ∧
      (∀ s ∈ Icc e 0, Real.exp (ρ s*k) * weightedNorm (phi F) (f s) ≤
        Real.sqrt 2 * (P + 128*C*S*(4*r₀*w s*V))) := by
  obtain ⟨C,hC,hhigh⟩ := EvolutionHigh.ev_E_high hα h1 hthin
  refine ⟨C,hC,?_⟩
  intro a e Q CΛ k ρ₀ S W V r₀ lam B ρ w w₂ N f z K L ha he hQ hCΛ hk hf₀ hr hsmall
    hS hB hl hb hm hn hae hlate hρI hρJ hW hV hr₀ hw hw₂ hN hz hNI hNJ hf
  obtain ⟨Φ,hΦ,hJ,hI⟩ := hhigh ha he hQ hCΛ hk hf₀ hB hl hb hm hn hae hlate
  have hq := zero_lt_one.trans_le (hC.trans hQ)
  have hD := Real.one_le_rpow (hC.trans hQ) (show 0 ≤ CΛ by linarith)
  have hp₀ := (Real.rpow_pos_of_pos hq _).trans_le hsmall
  have hρ₀ : 0 < ρ₀ := by linarith
  have hp (t : ℝ) (ht : t ∈ Icc a 0) := hp₀.trans_le (hm ht (right_mem_Icc.mpr ha.le) ht.2)
  have hlI (t : ℝ) (ht : t ∈ Icc a e) : lam t ≤ Q ^ CΛ := by
    have hh : (fun r => max (lam r) (Q ^ CΛ)) =ᵐ[volume.restrict (Icc a 0)]
        (fun _ => Q ^ CΛ) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [hae,ae_restrict_mem measurableSet_Ioo] with r hr hr'
      apply max_eq_right
      linarith [hr.1,hB r (Ioo_subset_Icc_self hr'),abs_nonneg (deriv lam r),abs_nonneg (deriv B r)]
    have hcl : Icc a 0 ⊆ closure (interior (Icc a 0)) := by rw [interior_Icc, closure_Ioo ha.ne]
    have hval := Measure.eqOn_of_ae_eq hh (hl.continuousOn.sup continuousOn_const)
      continuousOn_const hcl
    exact max_eq_right_iff.mp (hval (Icc_subset_Icc_right he.2 ht))
  have hlJ (t : ℝ) (ht : t ∈ Icc e 0) : lam t ≤ 32*ρ₀ := by
    linarith [hlate t ht,le_abs_self (lam t-lam 0),hB t (Icc_subset_Icc_left he.1 ht)]
  refine st_lin_high hΦ he hk hq hD (zero_le_one.trans hC) hρ₀ hS hl.continuousOn hp
    hB hlI hlJ hI hJ hρI hρJ hW hV hr₀ hw hw₂ (source_input hN hz) ?_ ?_ hf
  · simpa only [constant_norm] using hNI
  · simpa only [constant_norm] using hNJ


end Graph
end Gsqg.GraphDuhamel
