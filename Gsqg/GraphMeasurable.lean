module

public import Gsqg.GraphContinuity
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Strong measurability of the selected graph, Lemma 4.8(iii)

Unlike part (ii), the force has only a time L¹ norm. The argument first
controls multiplication of such a force by varying continuous operators
and then uses the integral equation, without taking any time supremum of
the force. The parameter topology away from the exceptional frequencies
is the ordinary topology of the positive reals.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
open Gsqg.Weighted (Front)
open Gsqg.EvolutionContinuity Gsqg.GraphContinuity

namespace Gsqg.GraphMeasurable

abbrev TimeL1 (s b : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 1 (volume.restrict (Ioc s b))

section Convergence

variable {s b τ K : ℝ} {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {fn : ℕ → ℝ → E} {f : ℝ → E}

/-- Strong time L¹ convergence of representatives, using a fixed interval
and its restricted measure. -/
structure InL1 (s b : ℝ) (fn : ℕ → ℝ → E) (f : ℝ → E) : Prop where
  seq : ∀ n, IntegrableOn (fn n) (Ioc s b)
  lim : IntegrableOn f (Ioc s b)
  norm : Tendsto (fun n => ∫ t in Ioc s b, ‖fn n t - f t‖) atTop (𝓝 0)

theorem InL1.of_tendsto {gn : ℕ → TimeL1 s b E} {g : TimeL1 s b E}
    (h : Tendsto gn atTop (𝓝 g)) : InL1 s b (fun n => gn n) g where
  seq n := L1.integrable_coeFn (gn n)
  lim := L1.integrable_coeFn g
  norm := by
    have he := tendsto_iff_dist_tendsto_zero.mp h
    refine he.congr' (Eventually.of_forall fun n => ?_)
    rw [L1.dist_eq_integral_dist]
    simp only [dist_eq_norm]

theorem InL1.const (hf : IntegrableOn f (Ioc s b)) : InL1 s b (fun _ => f) f :=
  ⟨fun _ => hf,hf,by simp⟩

theorem InL1.until (h : InL1 s b fn f) (ht : τ ≤ b) : InL1 s τ fn f where
  seq n := (h.seq n).mono_set (Ioc_subset_Ioc le_rfl ht)
  lim := h.lim.mono_set (Ioc_subset_Ioc le_rfl ht)
  norm := by
    refine squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) h.norm
    exact setIntegral_mono_set ((h.seq n).sub h.lim).norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h' =>
        Ioc_subset_Ioc le_rfl ht h')

theorem InL1.integral [NormedSpace ℝ E] (h : InL1 s b fn f) (hs : s ≤ b) :
    Tendsto (fun n => ∫ t in s..b, fn n t) atTop (𝓝 (∫ t in s..b, f t)) := by
  simp only [intervalIntegral.integral_of_le hs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h.norm
  rw [← integral_sub (h.seq n) h.lim]
  exact norm_integral_le_integral_norm _

variable [NormedSpace ℝ E] [NormedSpace ℝ G]
    {A : ℝ → E →L[ℝ] G} {An : ℕ → ℝ → E →L[ℝ] G}

private theorem applied (hA : ContinuousOn A (Icc s b))
    (hK : ∀ t ∈ Icc s b, ‖A t‖ ≤ K) (hf : IntegrableOn f (Ioc s b)) :
    IntegrableOn (fun t => A t (f t)) (Ioc s b) := by
  have hc : Continuous (fun p : (E →L[ℝ] G) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm := (hA.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  refine Integrable.mono' (hf.norm.const_mul K)
    (hc.comp_aestronglyMeasurable (hm.prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (A t).le_of_opNorm_le (hK t (Ioc_subset_Icc_self ht)) _

/-- Apply the operator difference to the *limit* force, which is not
assumed bounded. Its norm is a common integrable majorant up to a scalar. -/
private theorem applied_const (hf : IntegrableOn f (Ioc s b))
    (hAn : ∀ n, ContinuousOn (An n) (Icc s b)) (hA : ContinuousOn A (Icc s b))
    (hKn : ∀ n, ∀ t ∈ Icc s b, ‖An n t‖ ≤ K) (hK : ∀ t ∈ Icc s b, ‖A t‖ ≤ K)
    (ha : ∀ t ∈ Ioc s b, Tendsto (fun n => An n t) atTop (𝓝 (A t))) :
    InL1 s b (fun n t => An n t (f t)) (fun t => A t (f t)) := by
  have hgn := fun n => applied (hAn n) (hKn n) hf
  have hg := applied hA hK hf
  refine ⟨hgn,hg,?_⟩
  have hb : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc s b),
      ‖‖An n t (f t) - A t (f t)‖‖ ≤ (K + K) * ‖f t‖ := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    rw [norm_norm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((An n t).le_of_opNorm_le (hKn n t ht') _) ((A t).le_of_opNorm_le (hK t ht') _))
  have hl : ∀ᵐ t ∂volume.restrict (Ioc s b),
      Tendsto (fun n => ‖An n t (f t) - A t (f t)‖) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hcont : Continuous (fun P : E →L[ℝ] G => P (f t)) :=
      continuous_id.clm_apply continuous_const
    exact tendsto_iff_norm_sub_tendsto_zero.mp ((hcont.tendsto _).comp (ha t ht))
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    _ (fun n => ((hgn n).sub hg).norm.aestronglyMeasurable) (hf.norm.const_mul (K+K)) hb hl
  simpa only [integral_zero, Pi.sub_apply] using h

/-- Vary both factors. The additional discrepancy is controlled exactly
by K times the L¹ distance between the sources. -/
theorem InL1.apply (h : InL1 s b fn f)
    (hAn : ∀ n, ContinuousOn (An n) (Icc s b)) (hA : ContinuousOn A (Icc s b))
    (hKn : ∀ n, ∀ t ∈ Icc s b, ‖An n t‖ ≤ K) (hK : ∀ t ∈ Icc s b, ‖A t‖ ≤ K)
    (ha : ∀ t ∈ Ioc s b, Tendsto (fun n => An n t) atTop (𝓝 (A t))) :
    InL1 s b (fun n t => An n t (fn n t)) (fun t => A t (f t)) := by
  have hgn := fun n => applied (hAn n) (hKn n) (h.seq n)
  have hc := applied_const h.lim hAn hA hKn hK ha
  refine ⟨hgn,hc.lim,?_⟩
  have ht := (h.norm.const_mul K).add hc.norm
  rw [mul_zero, zero_add] at ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) ht
  have hi := ((h.seq n).sub h.lim).norm.const_mul K
  have hj := ((hc.seq n).sub hc.lim).norm
  simp only [Pi.sub_apply] at hi hj
  rw [← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_ae ((hgn n).sub hc.lim).norm (hi.add hj)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (An n t (f t)) _).trans
    (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact (An n t).le_of_opNorm_le (hKn n t (Ioc_subset_Icc_self hr)) _

omit [NormedSpace ℝ E] in
theorem InL1.add {gn : ℕ → ℝ → E} {g : ℝ → E} (h : InL1 s b fn f) (hg : InL1 s b gn g) :
    InL1 s b (fun n t => fn n t + gn n t) (fun t => f t + g t) := by
  have hgn := fun n => (h.seq n).add (hg.seq n)
  have hi := h.lim.add hg.lim
  refine ⟨hgn,hi,?_⟩
  have ht := h.norm.add hg.norm
  rw [add_zero] at ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) ht
  have hi₁ := ((h.seq n).sub h.lim).norm
  have hi₂ := ((hg.seq n).sub hg.lim).norm
  simp only [Pi.sub_apply] at hi₁ hi₂
  rw [← integral_add hi₁ hi₂]
  apply integral_mono_ae ((hgn n).sub hi).norm (hi₁.add hi₂)
  filter_upwards with t
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [add_sub_add_comm]
  exact norm_add_le _ _

end Convergence



section Propagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s b K : ℝ} {un fn : ℕ → ℝ → E} {u f : ℝ → E} {xn : ℕ → E} {x : E}
    {An : ℕ → ℝ → E →L[ℝ] E} {A : ℝ → E →L[ℝ] E}

omit [NormedSpace ℝ E] in
private theorem cut {t : ℝ} (hi : IntegrableOn f (Ioc s b)) (ht : t ∈ Icc s b) :
    IntervalIntegrable f volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hi.mono_set (Ioc_subset_Ioc le_rfl ht.2))

/-- Uniform convergence of paths with merely L¹ forces. The operator
difference only acts on the limit path. -/
theorem uniform_solution (hs : s ≤ b) (hK0 : 0 ≤ K)
    (hAn : ∀ n, ContinuousOn (An n) (Icc s b)) (hA : ContinuousOn A (Icc s b))
    (hKn : ∀ n, ∀ t ∈ Icc s b, ‖An n t‖ ≤ K) (hK : ∀ t ∈ Icc s b, ‖A t‖ ≤ K)
    (ha : ∀ t ∈ Ioc s b, Tendsto (fun n => An n t) atTop (𝓝 (A t)))
    (h : InL1 s b fn f) (hx : Tendsto xn atTop (𝓝 x))
    (hun : ∀ n, Solution s b (An n) (fn n) (xn n) (un n)) (hu : Solution s b A f x u) :
    TendstoUniformlyOn un u atTop (Icc s b) := by
  have hi : IntegrableOn u (Ioc s b) := (hu.cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hd := (applied_const hi hAn hA hKn hK ha).add h
  have ht := ((hx.sub_const x).norm.add hd.norm).mul_const (Real.exp (K * (b-s)))
  rw [sub_self, norm_zero, zero_add, zero_mul] at ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro t hst
  rw [dist_comm, dist_eq_norm]
  have hi' : IntegrableOn (un n) (Ioc s b) := ((hun n).cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hj := (applied (hAn n) (hKn n) hi').add (h.seq n)
  rw [← intervalIntegral.integral_of_le hs] at hn
  refine lt_of_le_of_lt ?_ hn
  refine norm_from_integral (u := fun r => un n r - u r)
    (f := fun r => (An n r (un n r) + fn n r) - (A r (u r) + f r))
    hK0 ((hun n).cont.fun_sub hu.cont) ?_ (((hd.seq n).sub hd.lim).norm)
    (fun _ _ => norm_nonneg _) ?_ t hst
  · intro r hr
    rw [(hun n).eqn r hr, hu.eqn r hr]
    have hj' : IntegrableOn (fun t => An n t (un n t) + fn n t) (Ioc s b) := hj
    rw [intervalIntegral.integral_sub (cut hj' hr) (cut hd.lim hr)]
    exact add_sub_add_comm _ _ _ _
  · filter_upwards with r
    intro hr
    have he : An n r (un n r) + fn n r - (An n r (u r) + fn n r) =
        An n r (un n r - u r) := by rw [add_sub_add_right_eq_sub, map_sub]
    have ht' := norm_sub_le_norm_sub_add_norm_sub (An n r (un n r) + fn n r)
      (An n r (u r) + fn n r) (A r (u r) + f r)
    rw [he] at ht'
    exact ht'.trans (add_le_add ((An n r).le_of_opNorm_le
      (hKn n r (Ioc_subset_Icc_self hr)) _) le_rfl)

omit [NormedSpace ℝ E] in
private theorem restrict_tendsto (hun : ∀ n, ContinuousOn (un n) (Icc s b))
    (hu : ContinuousOn u (Icc s b)) (huc : TendstoUniformlyOn un u atTop (Icc s b)) :
    Tendsto (fun n => (⟨(Icc s b).domRestrict (un n), continuousOn_iff_continuous_domRestrict.mp
      (hun n)⟩ : C(Icc s b,E))) atTop
      (𝓝 (⟨(Icc s b).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu⟩ : C(Icc s b,E))) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp huc)

omit [NormedSpace ℝ E] in
private theorem uniform_bound (hun : ∀ n, ContinuousOn (un n) (Icc s b))
    (hu : ContinuousOn u (Icc s b)) (huc : TendstoUniformlyOn un u atTop (Icc s b)) :
    ∃ C, (∀ n, ∀ t ∈ Icc s b, ‖un n t‖ ≤ C) ∧ ∀ t ∈ Icc s b, ‖u t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _
    (restrict_tendsto hun hu huc)).exists_norm_le
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ⟨max C D,?_,fun t ht => (hD t ht).trans (le_max_right _ _)⟩
  intro n t ht
  let v : C(Icc s b,E) := ⟨_,continuousOn_iff_continuous_domRestrict.mp (hun n)⟩
  exact (v.norm_coe_le_norm ⟨t,ht⟩).trans
    ((hC _ (mem_range_self n)).trans (le_max_left _ _))

theorem pairing_limit (P : E →L[ℝ] E →L[ℝ] ℂ) (hs : s ≤ b)
    (h : InL1 s b fn f)
    (hun : ∀ n, ContinuousOn (un n) (Icc s b)) (hu : ContinuousOn u (Icc s b))
    (huc : TendstoUniformlyOn un u atTop (Icc s b)) :
    Tendsto (fun n => ∫ r in s..b, P (un n r) (fn n r)) atTop
      (𝓝 (∫ r in s..b, P (u r) (f r))) := by
  obtain ⟨C,hC,hD⟩ := uniform_bound hun hu huc
  refine (h.apply (An := fun n t => P (un n t)) (A := fun t => P (u t))
    (K := ‖P‖ * C) (fun n => P.continuous.comp_continuousOn (hun n))
    (P.continuous.comp_continuousOn hu) ?_ ?_ ?_).integral hs
  · exact fun n t ht => (P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC n t ht) (norm_nonneg _))
  · exact fun t ht => (P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hD t ht) (norm_nonneg _))
  · exact fun t ht => (P.continuous.tendsto _).comp (huc.tendsto_at (Ioc_subset_Icc_self ht))

end Propagator



set_option maxHeartbeats 600000

section Graph

variable {α δ M s b τ : ℝ} (hα : 0 < α) (h1 : α < 1)
    {F : Front} {m : ℕ} {dn : ℕ → Coeff δ M s b} {d : Coeff δ M s b}
    {Nn : ℕ → ℝ → Space F m} {N : ℝ → Space F m}
    {xn : ℕ → Space F m} {x : Space F m}

def multiplier (F : Front) (m : ℕ) (d : Coeff δ M s b) (t : ℝ) :=
  ((Complex.I * (d.κ t : ℂ)) • ContinuousLinearMap.id ℂ (Space F m)).restrictScalars ℝ

theorem multiplier_cont (F : Front) (m : ℕ) (d : Coeff δ M s b) :
    ContinuousOn (multiplier F m d) (Icc s b) :=
  (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn d.contκ)).smul
      continuousOn_const)

theorem multiplier_bound (F : Front) (m : ℕ) (d : Coeff δ M s b) (t : ℝ) (ht : t ∈ Icc s b) :
    ‖multiplier F m d t‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((d.positiveκ t ht).le.trans (d.inside t ht).1.2) ?_
  intro x
  change ‖(Complex.I * (d.κ t : ℂ)) • x‖ ≤ M * ‖x‖
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (d.positiveκ t ht)]
  exact mul_le_mul_of_nonneg_right (d.inside t ht).1.2 (norm_nonneg _)

theorem force_converges (v : Varies dn d) (h : InL1 s b Nn N) :
    InL1 s b (fun n => force (dn n) (Nn n)) (force d N) := by
  refine h.apply (fun n => multiplier_cont F m (dn n)) (multiplier_cont F m d)
    (fun n => multiplier_bound F m (dn n)) (multiplier_bound F m d) ?_
  intro t ht
  have hl : Tendsto (fun n => (Complex.I * ((dn n).κ t : ℂ)) • ContinuousLinearMap.id ℂ
      (Space F m)) atTop (𝓝 ((Complex.I * (d.κ t : ℂ)) • ContinuousLinearMap.id ℂ
        (Space F m))) :=
    (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
      (v.freq t ht))).smul tendsto_const_nhds
  exact ((ContinuousLinearMap.continuous_restrictScalars ℝ).tendsto _).comp hl

theorem auxiliary_converges (v : Varies dn d) (ht : τ ∈ Icc s b)
    (hx : Tendsto xn atTop (𝓝 x)) :
    TendstoUniformlyOn (fun n => auxiliary hα h1 (dn n) ht (xn n))
      (auxiliary hα h1 d ht x) atTop (Icc s τ) := by
  have hu := terminal_uniform_convergence
    (fun n => auxiliary_solution hα h1 (dn n) ht (xn n))
    (auxiliary_solution hα h1 d ht x)
    (fun n => ((dn n).homogeneous hα h1 F m).until ht.2)
    ((d.homogeneous hα h1 F m).until ht.2)
    (fun _ => left_mem_Icc.mpr ht.1) (left_mem_Icc.mpr ht.1)
    tendsto_const_nhds hx (fun t hr => v.op hα h1 F m t ⟨hr.1,hr.2.trans ht.2⟩)
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  refine (hu.congr (Eventually.of_forall fun _ _ hr => ?_)).congr_right ?_
  · rw [EvolutionContinuity.extend, max_eq_right hr.1]
  · intro t hr
    rw [EvolutionContinuity.extend, max_eq_right hr.1]

theorem trace_converges (v : Varies dn d) (ht : τ ∈ Icc s b) (h : InL1 s b Nn N)
    (hx : Tendsto xn atTop (𝓝 x)) (hx0 : x ≠ 0) :
    Tendsto (fun n => initial hα h1 (dn n) (Nn n) ht (xn n)) atTop
      (𝓝 (initial hα h1 d N ht x)) := by
  have hu := auxiliary_converges hα h1 v ht hx
  have hy := auxiliary_solution hα h1 d ht x
  have hl := hu.tendsto_at (left_mem_Icc.mpr ht.1)
  have hp := pairing_limit (form F m) ht.1 ((force_converges v h).until ht.2)
    (fun n => (auxiliary_solution hα h1 (dn n) ht (xn n)).cont) hy.cont hu
  have hne : lift F m (auxiliary hα h1 d ht x s) ≠ 0 :=
    fun he => hy.initial_ne_zero ((d.homogeneous hα h1 F m).until ht.2) ht.1 hx0
      (lift_injective F m (he.trans (map_zero (lift F m)).symm))
  have hden := ((((lift F m).continuous.tendsto _).comp hl).norm.pow 2).inv₀
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  exact hp.neg.smul (hden.smul (((swap F m).continuous.tendsto _).comp hl))

theorem branch_converges (v : Varies dn d) (ht : τ ∈ Icc s b) (h : InL1 s b Nn N)
    {rn : ℕ → Exceptional.Branch} {r : Exceptional.Branch}
    (hr : ∀ᶠ n in atTop, rn n = r)
    (hx : r ≠ .zeroInitial → Tendsto xn atTop (𝓝 x) ∧ x ≠ 0) :
    Tendsto (fun n => branchTrace hα h1 (dn n) (Nn n) ht (xn n) (rn n)) atTop
      (𝓝 (branchTrace hα h1 d N ht x r)) := by
  refine Tendsto.congr' (f₁ := fun n => branchTrace hα h1 (dn n) (Nn n) ht (xn n) r)
    (hr.mono fun n e => congrArg (branchTrace hα h1 (dn n) (Nn n) ht (xn n)) e.symm) ?_
  cases r with
  | zeroInitial => exact tendsto_const_nhds
  | terminalZero =>
    have hv := hx (by intro he; cases he)
    exact trace_converges hα h1 v (right_mem_Icc.mpr (ht.1.trans ht.2)) h hv.1 hv.2
  | terminalEarly =>
    have hv := hx (by intro he; cases he)
    exact trace_converges hα h1 v ht h hv.1 hv.2

end Graph



section Selection

open Exceptional

variable {α δ M s b τ : ℝ} (hα : 0 < α) (h1 : α < 1)
    {F : Front} {m : ℕ} {dn : ℕ → Coeff δ M s b} {d : Coeff δ M s b}
    {Nn : ℕ → TimeL1 s b (Space F m)} {N : TimeL1 s b (Space F m)}
    {xn : ℕ → Space F m} {x : Space F m}

theorem source_time (N : TimeL1 s b (Space F m)) (hs : s ≤ b) :
    IntervalIntegrable (fun t => N t) volume s b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr (L1.integrable_coeFn N)

def trajectory (d : Coeff δ M s b) (ht : τ ∈ Icc s b) (x : Space F m)
    (D : Parameters) (k : ℝ) (N : TimeL1 s b (Space F m)) : C(Icc s b,Space F m) :=
  ⟨(Icc s b).domRestrict
     (selector hα h1 d (source_time N (ht.1.trans ht.2)) ht x D k),
    continuousOn_iff_continuous_domRestrict.mp
      (forward_solution hα h1 d (source_time N (ht.1.trans ht.2)) (ht.1.trans ht.2)
        (branchTrace hα h1 d N ht x (D.branch k))).cont⟩

/-- Simultaneous variation of the L¹ data and physical parameters,
for any eventually constant choice of the selection branch. -/
theorem trajectory_converges (v : Varies dn d) (ht : τ ∈ Icc s b)
    (h : Tendsto Nn atTop (𝓝 N)) {D : Parameters} {kn : ℕ → ℝ} {k : ℝ}
    (hr : ∀ᶠ n in atTop, D.branch (kn n) = D.branch k)
    (hx : D.branch k ≠ .zeroInitial → Tendsto xn atTop (𝓝 x) ∧ x ≠ 0) :
    Tendsto (fun n => trajectory hα h1 (dn n) ht (xn n) D (kn n) (Nn n))
      atTop (𝓝 (trajectory hα h1 d ht x D k N)) := by
  have hs := ht.1.trans ht.2
  have hn := InL1.of_tendsto h
  have hi := branch_converges hα h1 v ht hn hr hx
  have hh := uniform_solution hs (d.homogeneous hα h1 F m).op_nonneg
    (fun n => (dn n).op_cont hα h1 F m) (d.op_cont hα h1 F m)
    (fun n => (dn n).op_bound hα h1 F m) (d.op_bound hα h1 F m)
    (v.op hα h1 F m) (force_converges v hn) hi
    (fun n => forward_solution hα h1 (dn n) (source_time (Nn n) hs) hs _)
    (forward_solution hα h1 d (source_time N hs) hs _)
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hh)

end Selection



section Frequencies

open Exceptional

abbrev Frequencies := Ioi (0 : ℝ)

variable {α s b τ l U c : ℝ} (hα : 0 < α) (h1 : α < 1)
    {F : Front} {m : ℕ} {D : Parameters}

/-- The spectral input is continuity of the square up to the endpoints.
Beyond the band the growth has already been set to zero. -/
theorem growth_continuous (h : Spectral D c) (hp : ∀ k > 0, 0 ≤ D.σ k) :
    Continuous (fun k : Frequencies => D.σ k.val) := by
  have hc : Continuous (fun k : Frequencies => D.σ (min k.val c) ^ 2) :=
    h.continuous.comp_continuous (continuous_subtypeVal.min continuous_const)
      (fun k => ⟨le_min k.property.le h.band.le,min_le_right _ _⟩)
  refine hc.sqrt.congr ?_
  intro k
  by_cases hk : k.val ≤ c
  · rw [min_eq_left hk, Real.sqrt_sq (hp k.val k.property)]
  · have hle := le_of_not_ge hk
    rw [min_eq_right hle, h.above c le_rfl, h.above k.val hle]
    simp

/-- Each frequency uses the physical multiplier λ(t)k. The choice of
a bounding box is immaterial to the graph solution. -/
def graph (w : Slab l U s b) (ht : τ ∈ Icc s b) (D : Parameters)
    (Y : Frequencies → Space F m) (k : Frequencies) (N : TimeL1 s b (Space F m)) :
    C(Icc s b,Space F m) :=
  trajectory hα h1 (w.atMode k.property (show k.val ∈ Icc k.val k.val from ⟨le_rfl,le_rfl⟩))
    ht (Y k) D k.val N

theorem graph_box (w : Slab l U s b) (ht : τ ∈ Icc s b) (D : Parameters)
    (Y : Frequencies → Space F m) (k : Frequencies) (N : TimeL1 s b (Space F m))
    {lo hi : ℝ} (hl : 0 < lo) (hk : k.val ∈ Icc lo hi) :
    graph hα h1 w ht D Y k N = trajectory hα h1 (w.atMode hl hk) ht (Y k) D k.val N := rfl

variable {Y : Frequencies → Space F m}

/-- The two terminal vector families are combined into a single field Y
by choosing the appropriate vector in each nonzero branch. No condition
on this field is used at a branch jump, nor on the zero branch. -/
def RegularData (D : Parameters) (Y : Frequencies → Space F m) : Prop :=
  ∀ k : Frequencies, k.val ∉ D.exceptional → D.branch k.val ≠ .zeroInitial →
    ContinuousAt Y k ∧ Y k ≠ 0

theorem regular_of_energy
    (h : ∀ k : Frequencies, k.val ∉ D.exceptional → D.branch k.val ≠ .zeroInitial →
      ∀ q : ℕ → Frequencies, Tendsto q atTop (𝓝 k) → TerminalLimit (Y ∘ q) (Y k)) :
    RegularData D Y := by
  intro k hk hr
  exact ⟨tendsto_nhds_iff_seq_tendsto.mpr fun q hq => (h k hk hr q hq).graph,
    (h k hk hr (fun _ => k) tendsto_const_nhds).graph_ne⟩

theorem graph_converges_box (w : Slab l U s b) (ht : τ ∈ Icc s b)
    (hD : Spectral D c) (hp : ∀ k > 0, 0 ≤ D.σ k) (hY : RegularData D Y)
    {q : ℕ → Frequencies} {k : Frequencies} (hk : k.val ∉ D.exceptional)
    (hq : Tendsto q atTop (𝓝 k)) {lo hi : ℝ} (hl : 0 < lo) (hb : k.val ∈ Icc lo hi)
    (hbox : ∀ n, (q n).val ∈ Icc lo hi)
    {Nn : ℕ → TimeL1 s b (Space F m)} {N : TimeL1 s b (Space F m)}
    (h : Tendsto Nn atTop (𝓝 N)) :
    Tendsto (fun n => graph hα h1 w ht D Y (q n) (Nn n))
      atTop (𝓝 (graph hα h1 w ht D Y k N)) := by
  have hq' : Tendsto (fun n => (q n).val) atTop (𝓝 k.val) :=
    (continuous_subtypeVal.tendsto _).comp hq
  have hv := Slab.varies (wn := fun _ => w) (w := w) hl hbox hb tendsto_const_nhds hq'
    (fun _ _ => tendsto_const_nhds) (fun _ _ => tendsto_const_nhds)
  have hr := branch_eventually (F := fun _ => D) k.property hk hq' tendsto_const_nhds
    (((growth_continuous hD hp).tendsto _).comp hq) tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds
  simp_rw [graph_box hα h1 w ht D Y k N hl hb,
    fun n => graph_box hα h1 w ht D Y (q n) (Nn n) hl (hbox n)]
  exact trajectory_converges hα h1 hv ht h hr
    (fun he => ⟨(hY k hk he).1.tendsto.comp hq,(hY k hk he).2⟩)

/-- Joint sequential continuity at every regular frequency, with no
frequency bounds on the original sequence. -/
theorem graph_converges (w : Slab l U s b) (ht : τ ∈ Icc s b)
    (hD : Spectral D c) (hp : ∀ k > 0, 0 ≤ D.σ k) (hY : RegularData D Y)
    {q : ℕ → Frequencies} {k : Frequencies} (hk : k.val ∉ D.exceptional)
    (hq : Tendsto q atTop (𝓝 k))
    {Nn : ℕ → TimeL1 s b (Space F m)} {N : TimeL1 s b (Space F m)}
    (h : Tendsto Nn atTop (𝓝 N)) :
    Tendsto (fun n => graph hα h1 w ht D Y (q n) (Nn n))
      atTop (𝓝 (graph hα h1 w ht D Y k N)) := by
  have hl : 0 < k.val := k.property
  have hb : k.val ∈ Ioo (k.val / 2) (k.val + 1) := ⟨by linarith, by linarith⟩
  have hq' : Tendsto (fun n => (q n).val) atTop (𝓝 k.val) :=
    (continuous_subtypeVal.tendsto _).comp hq
  obtain ⟨i,hi⟩ := eventually_atTop.1 (hq'.eventually (Ioo_mem_nhds hb.1 hb.2))
  refine (tendsto_add_atTop_iff_nat i).mp ?_
  exact graph_converges_box hα h1 w ht hD hp hY hk ((tendsto_add_atTop_iff_nat i).mpr hq)
    (half_pos hl) (Ioo_subset_Icc_self hb)
    (fun n => Ioo_subset_Icc_self (hi (n+i) (Nat.le_add_left _ _)))
    ((tendsto_add_atTop_iff_nat i).mpr h)

/-- Lemma 4.8(iii) for a strongly measurable time L¹ source. At the
exceptional frequencies the trajectory is the actual selected solution,
with no exceptional-set continuity assertion. -/
theorem stronglyMeasurable_graph (w : Slab l U s b) (ht : τ ∈ Icc s b)
    (hD : Spectral D c) (hp : ∀ k > 0, 0 ≤ D.σ k) (hY : RegularData D Y)
    {N : Frequencies → TimeL1 s b (Space F m)} (hN : StronglyMeasurable N) :
    StronglyMeasurable fun k => graph hα h1 w ht D Y k (N k) := by
  refine hD.stronglyMeasurable_selector (graph hα h1 w ht D Y) ?_ ?_ hN
  · intro k hk
    refine continuous_iff_seqContinuous.mpr ?_
    intro u x hu
    exact graph_converges hα h1 w ht hD hp hY hk tendsto_const_nhds hu
  · intro x
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_seqContinuous.mpr ?_)
    intro u k hu
    exact graph_converges hα h1 w ht hD hp hY k.property
      ((continuous_subtypeVal.tendsto _).comp hu) tendsto_const_nhds

end Frequencies



section Distribution

open scoped ENNReal

variable {s b : ℝ} {E : Type*} [NormedAddCommGroup E]

abbrev TimeLinfty (s b : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E ∞ (volume.restrict (Ioc s b))

/-- The time L∞ to L¹ inclusion on a finite interval, using the same
representative almost everywhere. -/
def includeTime (g : TimeLinfty s b E) : TimeL1 s b E :=
  ((Lp.memLp g).mono_exponent (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).toLp g

theorem includeTime_ae (g : TimeLinfty s b E) :
    includeTime g =ᵐ[volume.restrict (Ioc s b)] g :=
  MemLp.coeFn_toLp _

theorem includeTime_cont : Continuous (includeTime (s := s) (b := b) (E := E)) := by
  let μ := volume.restrict (Ioc s b)
  refine (LipschitzWith.of_dist_le_mul (K := measureUnivNNReal μ) ?_).continuous
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  have h : ∀ᵐ t ∂μ, ‖(f-g) t‖ ≤ ‖f-g‖ := by
    have he : ∀ᵐ t ∂μ, ‖(f-g) t‖ₑ ≤ ‖f-g‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      exact ae_le_eLpNormEssSup
    exact he.mono fun _ ht => eNorm_le_iff_norm_le.mp ht
  have hd : ∀ᵐ t ∂μ, ‖(includeTime f - includeTime g) t‖ ≤ ‖f-g‖ := by
    filter_upwards [h, Lp.coeFn_sub f g, Lp.coeFn_sub (includeTime f) (includeTime g),
      includeTime_ae f, includeTime_ae g] with t ht hfg hij hi hj
    simpa only [hfg,hij,Pi.sub_apply,hi,hj] using ht
  simpa only [ENNReal.toReal_one, inv_one, Real.rpow_one] using
    (Lp.norm_le_of_ae_bound (norm_nonneg _) hd)

variable {T : Type*} [MeasurableSpace T]

private theorem strong_of_dist {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    {f : T → X} (h : ∀ x, Measurable (fun t => dist (f t) x)) : StronglyMeasurable f := by
  borelize X
  refine Measurable.stronglyMeasurable (measurable_of_isOpen ?_)
  intro S hS
  choose r hr hr' using fun x : S => Metric.isOpen_iff.mp hS x x.property
  let B (x : S) := Metric.ball x.val (r x)
  obtain ⟨I,hI,eI⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => Metric.isOpen_ball)
  have he : S = ⋃ x, B x := by
    refine le_antisymm ?_ (iUnion_subset fun x => hr' x)
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  rw [he,← eI]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hI fun x _ => measurableSet_lt (h x.val) measurable_const

/-- Assign zero only at parameters where the time slice fails to be
integrable. -/
def timeSlice (s b : ℝ) (g : ℝ → E) : TimeL1 s b E := by
  classical
  exact if h : IntegrableOn g (Ioc s b) volume then h.toL1 g else 0

theorem timeSlice_ae {g : ℝ → E} (h : IntegrableOn g (Ioc s b)) :
    timeSlice s b g =ᵐ[volume.restrict (Ioc s b)] g := by
  rw [timeSlice, dite_eq_left h]
  exact h.coeFn_toL1

/-- Measurability of the L¹ slices of a joint source, even if a null
set of exceptional slices occurs. -/
theorem strong_timeSlice [TopologicalSpace.SeparableSpace E] {g : T → ℝ → E}
    (hg : StronglyMeasurable (Function.uncurry g)) :
    StronglyMeasurable fun t => timeSlice s b (g t) := by
  classical
  let μ := volume.restrict (Ioc s b)
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  apply strong_of_dist
  intro x
  let S := {t | Integrable (g t) μ}
  have hS : MeasurableSet S := measurableSet_integrable hg
  let u := fun t => ∫ r, dist (g t r) (x r) ∂μ
  have hu : StronglyMeasurable u :=
    (hg.dist ((Lp.stronglyMeasurable x).comp_measurable measurable_snd)).integral_prod_right'
  have he : (fun t => dist (timeSlice s b (g t)) x) =
      S.piecewise u (fun _ => dist 0 x) := by
    funext t
    by_cases h : t ∈ S
    · rw [piecewise_eq_of_mem _ _ _ h, L1.dist_eq_integral_dist]
      exact integral_congr_ae ((timeSlice_ae (s := s) (b := b) h).mono
        fun r hr => congrArg (fun z => dist z (x r)) hr)
    · have hn : ¬ IntegrableOn (g t) (Ioc s b) := h
      rw [piecewise_eq_of_notMem _ _ _ h, timeSlice, dite_eq_right hn]
  rw [he]
  exact hu.measurable.piecewise hS measurable_const

end Distribution

section Applications

open Exceptional
variable {α s b τ l U c : ℝ} (hα : 0 < α) (h1 : α < 1)
    {F : Front} {m : ℕ} {D : Parameters} {Y : Frequencies → Space F m}

/-- The L∞ case in Lemma 4.8(iii). -/
theorem stronglyMeasurable_graph_inf (w : Slab l U s b) (ht : τ ∈ Icc s b)
    (hD : Spectral D c) (hp : ∀ k > 0, 0 ≤ D.σ k) (hY : RegularData D Y)
    {N : Frequencies → TimeLinfty s b (Space F m)} (hN : StronglyMeasurable N) :
    StronglyMeasurable fun k => graph hα h1 w ht D Y k (includeTime (N k)) :=
  stronglyMeasurable_graph hα h1 w ht hD hp hY (includeTime_cont.comp_stronglyMeasurable hN)

/-- Last sentence of the proof of 4.8(iii), including the map into
continuous graph paths. -/
theorem stronglyMeasurable_graph_joint (w : Slab l U s b) (ht : τ ∈ Icc s b)
    (hD : Spectral D c) (hp : ∀ k > 0, 0 ≤ D.σ k) (hY : RegularData D Y)
    {N : Frequencies → ℝ → Space F m} (hN : StronglyMeasurable (Function.uncurry N)) :
    StronglyMeasurable fun k => graph hα h1 w ht D Y k (timeSlice s b (N k)) :=
  stronglyMeasurable_graph hα h1 w ht hD hp hY (strong_timeSlice hN)

end Applications

end Gsqg.GraphMeasurable
