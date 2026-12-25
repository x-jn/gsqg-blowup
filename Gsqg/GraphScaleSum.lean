module

public import Gsqg.GraphScaleSeries

@[expose] public section

/-!
# The two nonlinear sums in Lemma 3.20(c)

Both original diagonal series converge normally with one weighted
horizontal derivative at the prescribed analytic radius. The difference
of the scaled derivatives is the series estimated by GraphScaleSeries.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Gsqg.GraphScaleSum
open GraphScaleSeries
open GraphFrequency (StripMeasure)
open ModeIntegral (Family)
open ModeCount (Index slots through degree multiplicity)
open VerticalJet (Jet component)
open ModeVarying (lower)
open Wiener (analytic joint horizontal Absolute)
open AnalyticGraph (mass IsGraph dX)
open Multilinear (frequencies)
open StarProduct (synth)
open GraphTameHigh (Profile cut)

variable {μ : Measure ℝ} {m n : ℕ} {E : Set ℝ} [CompactSpace E]
    {l L b r : ℝ} {χ : ℝ → ℝ} {f : ℝ → Jet E (m+1)}
    (P : Family (Fin n) E (m+1))

/-- Charge the output frequency to one slot, with the weight measured
at the original scale even in the second series. -/
theorem pay (hl : 0 ≤ l) (hχ : Change χ b)
    {a : Index (Fin n)} (ha : (∑ i, a i) ≤ m)
    (k : Fin n → ℝ) (y : E) :
    (1+l*|∑ i,k i|) * ‖(alternate P hl hχ).term a 0 k y‖ ≤
      sensitivity P.α P.c P.q m 1 * 8^n * bill P (max P.lambda l) a k := by
  let M := max P.lambda l
  have hM : 0 ≤ M := le_trans hl (le_max_right ..)
  have hc := cost_pos P
  have hi := massK_nonneg P.α
  have hτ := tailCost_nonneg P.alpha_pos
  have hs := sensitivity_pos P zero_lt_one
  have hf : (1+l*|∑ i,k i|) ≤ ∑ i, (1+M*|k i|) := by
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hn := P.card
    rw [Fintype.card_fin] at hn
    refine add_le_add (by exact_mod_cast (by omega : 1 ≤ n)) ?_
    exact mul_le_mul (le_max_right ..) (abs_sum_le_sum_abs ..) (abs_nonneg _) hM
  have hh : ‖(alternate P hl hχ).term a 0 k y‖ ≤
      sensitivity P.α P.c P.q m 1 * 8^n * pool P M a k := by
    apply to_pool P hM (by positivity)
    intro S hS
    refine (term_le (alternate P hl hχ) ha (show l ≤ M from le_max_right ..) hS k y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (block_pos P hM ..)
    change cost P.α P.c P.q m * 8^n * massK P.α ≤ _
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold sensitivity
    apply mul_le_mul_of_nonneg_left _ hc
    linarith
  refine (mul_le_mul hf hh (norm_nonneg _) (sum_nonneg (fun _ _ => by positivity))).trans_eq ?_
  change _ = _ * bill P M a k
  unfold bill price pool
  simp_rw [← sum_mul,← mul_sum]
  ring

def truncated (k : Fin n → ℝ) :=
  lower (Nat.le_succ m) (P.coefficientJet 0 k)

theorem tuple (hl : 0 ≤ l) (hχ : Change χ b) (k : Fin n → ℝ) :
    (1+l*|∑ i,k i|) * ‖truncated (alternate P hl hχ) k‖ ≤
      sensitivity P.α P.c P.q m 1 * 8^n * ∑ a ∈ through (Fin n) m,
        (multiplicity a : ℝ) * bill P (max P.lambda l) a k := by
  let Q := alternate P hl hχ
  have hp := P.scale.trans (le_max_left P.lambda l)
  have hw := sensitivity_pos P zero_lt_one
  rw [GraphTame.norm_range,ModeCount.sum_through,mul_sum,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  have hr'' := hr'.trans (Nat.le_succ m)
  rw [← le_div_iff₀' (by positivity)]
  refine (ContinuousMap.norm_le _ (div_nonneg (mul_nonneg (by positivity)
    (sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (bill_pos P hp ..)))
      (by positivity))).mpr ?_
  intro y
  rw [le_div_iff₀' (by positivity),truncated,ModeVarying.lower_component _ hr',
    Q.coefficientJet_leibniz hr'']
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ha' := (ModeCount.mem_degree.mp (show a ∈ degree (Fin n) r from ha)).trans_le hr'
  rw [norm_mul,Complex.norm_natCast,mul_left_comm,mul_left_comm (sensitivity .. * 8^n)]
  exact mul_le_mul_of_nonneg_left (pay P hl hχ ha' k y) (Nat.cast_nonneg _)

theorem weighted (hf : P.A = fun _ => f) (hl : 0 ≤ l) (hχ : Change χ b)
    (hc : l ≤ 2*P.lambda) (r : ℝ) (k : Fin n → ℝ) :
    ‖truncated (alternate P hl hχ) k‖ₑ * joint 1 r l (∑ i,k i) ≤
      ENNReal.ofReal (sensitivity P.α P.c P.q m 1 * 8^n * 1) *
        (2 * 2^n) * charge f r P.lambda n k := by
  have hm := P.scale.trans (le_max_left P.lambda l)
  have h := ENNReal.ofReal_le_ofReal (tuple P hl hχ k)
  have ht (a : Index (Fin n)) :=
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (multiplicity a)) (bill_pos P hm a k)
  rw [ENNReal.ofReal_mul (by positivity),ofReal_norm,ENNReal.ofReal_mul'
    (sum_nonneg (fun a _ => ht a)), ENNReal.ofReal_sum_of_nonneg (fun a _ => ht a),
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one] at h
  rw [joint,pow_one,horizontal,mul_comm (analytic ..), ← mul_assoc, mul_comm ‖_‖ₑ,mul_one]
  refine (mul_le_mul_left h _).trans ?_
  rw [mul_assoc,mul_assoc _ (2 * (2:ℝ≥0∞)^n)]
  apply mul_le_mul_right
  rw [charge,sum_mul,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc,
    mul_left_comm (2*(2:ℝ≥0∞)^n)]
  exact mul_le_mul_right (invoice_bound P hf hm (max_le (by linarith [P.scale]) hc) ..) _

/-- Project inside the pushforward seminorm, then apply the full weight. -/
theorem push {G : ℝ → Jet E (m+1)} (h : KernelFrequency.Output μ (P.coefficientJet 0) G)
    (r : ℝ) :
    mass μ 1 r P.lambda (fun t => lower (Nat.le_succ m) (G t)) ≤
      ∫⁻ k, ‖truncated P k‖ₑ * joint 1 r P.lambda (∑ i, k i) ∂frequencies (Fin n) μ := by
  let S (k : Fin n → ℝ) := ∑ i, k i
  let T := lower (E := E) (Nat.le_succ m)
  let q := (normSeminorm ℝ (Jet E m)).comp (T.restrictScalars ℝ).toLinearMap
  have hs : Measurable S := by unfold S; fun_prop
  have hi : Integrable (truncated P) (frequencies (Fin n) μ) := T.integrable_comp h.source
  have ho := T.integrable_comp h.result
  have hμ : μ.withDensity (fun k => ‖T (G k)‖ₑ) ≤
      ((frequencies (Fin n) μ).withDensity (fun k => ‖truncated P k‖ₑ)).map S := by
    refine Measure.le_iff.mpr fun s hms => ?_
    rw [withDensity_apply _ hms,Measure.map_apply hs hms,withDensity_apply _ (hs hms),
      ← ofReal_integral_norm_eq_lintegral_eNorm ho.integrableOn,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi.integrableOn]
    exact ENNReal.ofReal_le_ofReal (h.bound q (continuous_norm.comp T.continuous) s hms)
  have hw := Wiener.measurable_joint 1 r P.lambda
  change (∫⁻ k, ((fun k => ‖T (G k)‖ₑ) * joint 1 r P.lambda) k ∂μ) ≤ _
  rw [← lintegral_withDensity_eq_lintegral_mul₀ ho.1.eNorm hw.aemeasurable]
  refine (lintegral_mono' hμ (le_refl _)).trans_eq ?_
  rw [lintegral_map hw hs]
  exact lintegral_withDensity_eq_lintegral_mul₀ hi.1.eNorm (hw.comp hs).aemeasurable


variable [SigmaFinite μ]

theorem output (hm : StripMeasure μ)
    (hA : ∀ i, IsGraph μ 1 0 P.lambda (P.A i))
    {G : ℝ → Jet E (m+1)} (hg : Integrable G μ)
    (hG : ∀ x (y : E), component E (m+1) 0 (synth μ G x) y = P.form μ 0 x y) :
    ∃ H, KernelFrequency.Output μ (P.coefficientJet 0) H ∧ G =ᵐ[μ] H := by
  have hd := fun a ha => GraphSlots.vertical_domain P (a := a) le_rfl
    (fun i => GraphSlots.of_full (hA i)) ha
  have hi := P.coefficientJet_integrable 0 (hd 0 (by simp)) (fun a ha => hd a ha.le)
  obtain ⟨H,hH⟩ := KernelFrequency.output hm.frequency hi
  refine ⟨H,hH,hm.injective hg hH.result ?_⟩
  funext x
  apply VerticalJet.coord_zero_injective E (m+1) P.pieces P.unique
  rw [← VerticalJet.component_val E (m+1) 0,Fin.val_zero]
  exact ContinuousMap.ext fun y => (hG x y).trans (GraphDerivative.form_inverse P hH hd x y).symm

def project (G : ℕ → ℝ → Jet E (m+1)) (j : ℕ) (t : ℝ) :=
  lower (Nat.le_succ m) (G j t)

theorem mode {j : ℕ} (P : Family (Fin (j+2)) E (m+1))
    (hm : StripMeasure μ) (hr : 0 ≤ r) (hf : StronglyMeasurable f)
    (hA : P.A = fun _ => f) (hF : IsGraph μ 2 r P.lambda f) (hs : cut μ r P.lambda 1 f ≤ 1/64)
    (hl : 0 ≤ l) (hχ : Change χ b) (hc : l ≤ 2*P.lambda)
    {G : ℝ → Jet E (m+1)} (hg : Integrable G μ)
    (hG : ∀ x (y : E), component E (m+1) 0 (synth μ G x) y =
      (alternate P hl hχ).form μ 0 x y) :
    mass μ 1 r l (fun t => lower (Nat.le_succ m) (G t)) ≤
      coefficient P.α P.c P.q m 1 * ENNReal.ofReal 1 *
      mass μ 2 r P.lambda f ^ 2 * (1+mass μ 2 r P.lambda f)^m * (2⁻¹)^j := by
  have hi (i) : IsGraph μ 1 0 l (P.A i) := by
    rw [hA]
    refine ⟨hF.measurable,?_⟩
    exact (TameNorm.compare_mass hl P.scale (by norm_num : (1:ℝ) ≤ 2) hc _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hF.mono (by decide : 1 ≤ 2) hr).finite)
  obtain ⟨H,hH,he⟩ := output (alternate P hl hχ) hm hi hg hG
  have he' : mass μ 1 r l (fun t => lower (Nat.le_succ m) (G t)) =
      mass μ 1 r l (fun t => lower (Nat.le_succ m) (H t)) := by
    apply lintegral_congr_ae
    filter_upwards [he] with t ht; rw [ht]
  refine he'.trans_le ((push _ hH r).trans ?_)
  refine (lintegral_mono (weighted P hA hl hχ hc r)).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact (mul_le_mul_right (charge_integral hm hr P.scale hf hs (by omega : 2 ≤ j+2)) _).trans
    (geometric (sensitivity_pos P zero_lt_one) j)

variable (Q : Profile E (m+1))

/-- The conclusion uses the same radius r as the given data. -/
theorem absolute (hm : StripMeasure μ) (hr : 0 ≤ r) (hf : StronglyMeasurable f)
    (hF : IsGraph μ 2 r Q.L f) (hs : cut μ r Q.L 1 f ≤ 1/64)
    (hl : 0 ≤ l) (hχ : Change χ b) (hc : l ≤ 2*Q.L)
    {G : ℕ → ℝ → Jet E (m+1)} (hg : ∀ j, Integrable (G j) μ)
    (hG : ∀ j x (y : E), component E (m+1) 0 (synth μ (G j) x) y =
      (alternate (diagonal Q hf j) hl hχ).form μ 0 x y) :
    Absolute μ (joint 1 r l) (project G) := by
  refine ⟨fun j => ((lower (E := E) (Nat.le_succ m)).integrable_comp (hg j)).1,?_⟩
  refine (tsum_le_tsum fun j => mode (diagonal Q hf j) hm hr hf rfl hF hs hl hχ hc
    (hg j) (hG j)).trans_lt ?_
  change (∑' j : ℕ, coefficient Q.α Q.c Q.w m 1 * ENNReal.ofReal 1 *
    mass μ 2 r Q.L f ^ 2 * (1+mass μ 2 r Q.L f)^m * (2⁻¹)^j) < _
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  have := coefficient_finite Q.α Q.c Q.w m 1
  have := hF.finite
  finiteness


def limit (G : ℕ → ℝ → Jet E (m+1)) (t : ℝ) := ∑' j, project G j t

omit [SigmaFinite μ] in
theorem form_series {G : ℕ → ℝ → Jet E (m+1)}
    {R : ℕ → ℝ → E → ℂ} (hr : 0 ≤ r) (hg : ∀ j, Integrable (G j) μ)
    (hR : ∀ j x (y : E), component E (m+1) 0 (synth μ (G j) x) y = R j x y)
    (ha : Absolute μ (joint 1 r l) (project G)) (x : ℝ) (y : E) :
    HasSum (fun j => R j x y) (component E m 0 (synth μ (limit G) x) y) := by
  have h (j : ℕ) : component E m 0 (synth μ (project G j) x) y = R j x y := by
    unfold project
    rw [StarProduct.synth_map _ (hg j),ModeVarying.lower_component _ (Nat.zero_le m),hR]
  simp_rw [← h]
  exact ((KernelSeries.synth_hasSum ha hr x).mapL (component E m 0)).mapL
    (ContinuousMap.evalCLM ℂ y)

omit [SigmaFinite μ] in
theorem sum_difference {G H : ℕ → ℝ → Jet E (m+1)} {D : ℕ → ℝ → Jet E m}
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hl : 0 ≤ l)
    (hg : Absolute μ (joint 1 r L) (project G))
    (hh : Absolute μ (joint 1 r l) (project H))
    (hD : ∀ j, D j =ᵐ[μ] fun t => lower (Nat.le_succ m) (dX L (G j) t - dX l (H j) t)) :
    (fun t => ∑' j, D j t) =ᵐ[μ] dX L (limit G) - dX l (limit H) := by
  have hs := (KernelSeries.dX_absolute hg hL).ae_summable (AnalyticGraph.one_le_joint 0 hr L)
  have hs' := (KernelSeries.dX_absolute hh hl).ae_summable (AnalyticGraph.one_le_joint 0 hr l)
  filter_upwards [ae_all_iff.mpr hD,hs,hs'] with t ht hu hv
  have e (j) : D j t = dX L (project G j) t - dX l (project H j) t := by
    rw [ht j,map_sub,dX,dX,map_smul,map_smul]
    rfl
  simp_rw [e]
  rw [hu.of_norm.tsum_sub hv.of_norm]
  simp only [limit,dX, Pi.sub_apply,tsum_const_smul'']

omit [SigmaFinite μ] in
theorem derivative {G H : ℝ → Jet E m} (hr : 0 ≤ r) (hL : 0 ≤ L) (hl : 0 ≤ l)
    (hg : IsGraph μ 1 r L G) (hh : IsGraph μ 1 r l H) (x : ℝ) :
    HasDerivAt (fun s => synth μ G (x+L*s) - synth μ H (x+l*s))
      (synth μ (dX L G - dX l H) x) 0 := by
  have h := (hg.synth_deriv hr hL x 0).sub (hh.synth_deriv hr hl x 0)
  have hi := Push.integrable_phase ((hg.dx hL).1.integrable hr) measurable_id x
  have hi' := Push.integrable_phase ((hh.dx hl).1.integrable hr) measurable_id x
  simp only [mul_zero,add_zero] at h
  unfold synth
  simp only [Pi.sub_apply,smul_sub]
  simp only [id_eq] at hi hi'
  rw [integral_sub hi hi']
  exact h

/-- Two separate limits, with no cancellation needed for existence.
The nonlinear remainder is differentiated in the scaled coordinates. -/
structure Sums (μ : Measure ℝ) [SigmaFinite μ] (r : ℝ)
    (hf : StronglyMeasurable f) (hl : 0 ≤ l) (hχ : Change χ b)
    (G H : ℝ → Jet E m) : Prop where
  first : IsGraph μ 1 r Q.L G
  second : IsGraph μ 1 r l H
  sum₁ : ∀ x (y : E), HasSum (fun j => (diagonal Q hf j).form μ 0 x y)
    (component E m 0 (synth μ G x) y)
  sum₂ : ∀ x (y : E), HasSum (fun j => (alternate (diagonal Q hf j) hl hχ).form μ 0 x y)
    (component E m 0 (synth μ H x) y)
  scaled : ∀ x, HasDerivAt (fun s => synth μ G (x+Q.L*s) - synth μ H (x+l*s))
    (synth μ (dX Q.L G - dX l H) x) 0

/-- Lemma 3.20(c) for the two nonlinear sums themselves. -/
theorem nl_lam_c (hm : StripMeasure μ) (hr : 0 ≤ r)
    (hf : StronglyMeasurable f) (hF : IsGraph μ 2 r Q.L f)
    (hs : cut μ r Q.L 1 f ≤ 1/64)
    (hQ : Q.χ = fun _ => 1) (hχ : Change χ b)
    (hL : 0 < L) (hL' : L ≤ Q.L) (hc : |l-Q.L| ≤ Q.L/2) :
    ∃ (hl : 0 ≤ l) (G H : ℝ → Jet E m), Sums Q μ r hf hl hχ G H ∧
      IsGraph μ 0 r Q.L (dX Q.L G - dX l H) ∧
      mass μ 0 r Q.L (dX Q.L G - dX l H) ≤
        constant Q.α Q.c Q.w m L * ENNReal.ofReal (|l-Q.L| + error Q.α b) *
          mass μ 2 r Q.L f ^ 2 * (1+mass μ 2 r Q.L f)^m := by
  obtain ⟨hl,D,hD,_,hI,hb⟩ := nl_lam_c_nonlinear Q hm hr hf hF hs hQ hχ hL hL' hc
  choose G H hg hh hG hH he using fun j => (hD j).modes
  have hG' := absolute Q hm hr hf hF hs Q.scale uncut (by linarith [Q.scale]) hg
    (fun j x y => by
      rw [hG]
      simp only [alternate,replace,GraphScale.rescale,diagonal,Profile.family,hQ])
  have hH' := absolute Q hm hr hf hF hs hl hχ (by linarith [(abs_le.mp hc).2]) hh hH
  have hg' : IsGraph μ 1 r Q.L (limit G) := KernelSeries.sum_graph hG' hr
  have hh' : IsGraph μ 1 r l (limit H) := KernelSeries.sum_graph hH' hr
  have he' := sum_difference hr Q.scale hl hG' hH' he
  have heq : mass μ 0 r Q.L (dX Q.L (limit G) - dX l (limit H)) =
      mass μ 0 r Q.L (fun t => ∑' j, D j t) := by
    apply lintegral_congr_ae
    filter_upwards [he'] with t ht
    rw [← ht]
  refine ⟨hl,limit G,limit H,⟨hg',hh',?_,?_,derivative hr Q.scale hl hg' hh'⟩,
    ⟨hI.measurable.congr he',heq.trans_lt hI.finite⟩,heq.trans_le hb⟩
  · exact form_series (R := fun j x y => (diagonal Q hf j).form μ 0 x y) hr hg hG hG'
  · exact form_series (R := fun j x y =>
      (alternate (diagonal Q hf j) hl hχ).form μ 0 x y) hr hh hH hH'



theorem physical {hf : StronglyMeasurable f} {hl : 0 ≤ l} {hχ : Change χ b}
    {G H : ℝ → Jet E m} (h : Sums Q μ r hf hl hχ G H) (x : ℝ) (y : E) :
    HasDerivAt (fun s =>
      (∑' j, (diagonal Q hf j).form μ 0 (x+Q.L*s) y) -
      ∑' j, (alternate (diagonal Q hf j) hl hχ).form μ 0 (x+l*s) y)
      (component E m 0 (synth μ (dX Q.L G - dX l H) x) y) 0 := by
  let T := ((ContinuousMap.evalCLM ℂ y).comp (component E m 0)).restrictScalars ℝ
  have hd := T.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.scaled x)
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    dsimp only [Function.comp_apply]
    rw [(h.sum₁ _ y).tsum_eq,(h.sum₂ _ y).tsum_eq,map_sub]
    rfl

/-- The low and high norms and the graph itself are invariant under
replacement of a Fourier coefficient by a measurable representative. -/
theorem nl_lam_c_graph (hm : StripMeasure μ) (hr : 0 ≤ r)
    (hF : IsGraph μ 2 r Q.L f) (hs : cut μ r Q.L 1 f ≤ 1/64)
    (hQ : Q.χ = fun _ => 1) (hχ : Change χ b)
    (hL : 0 < L) (hL' : L ≤ Q.L) (hc : |l-Q.L| ≤ Q.L/2) :
    ∃ (v : ℝ → Jet E (m+1)) (hv : StronglyMeasurable v)
      (hl : 0 ≤ l) (G H : ℝ → Jet E m), f =ᵐ[μ] v ∧ synth μ f = synth μ v ∧
      Sums Q μ r hv hl hχ G H ∧ IsGraph μ 0 r Q.L (dX Q.L G - dX l H) ∧
      mass μ 0 r Q.L (dX Q.L G - dX l H) ≤
        constant Q.α Q.c Q.w m L * ENNReal.ofReal (|l-Q.L| + error Q.α b) *
          mass μ 2 r Q.L f ^ 2 * (1+mass μ 2 r Q.L f)^m := by
  let v := hF.measurable.mk f
  have hv : StronglyMeasurable v := hF.measurable.stronglyMeasurable_mk
  have he : f =ᵐ[μ] v := hF.measurable.ae_eq_mk
  have hmass : mass μ 2 r Q.L f = mass μ 2 r Q.L v := by
    apply lintegral_congr_ae
    filter_upwards [he] with t ht; rw [ht]
  have ht : cut μ r Q.L 1 f = cut μ r Q.L 1 v := by
    have hw : GraphTameHigh.weight Q.L 1 f =ᵐ[μ] GraphTameHigh.weight Q.L 1 v := by
      filter_upwards [he] with t ht
      unfold GraphTameHigh.weight
      rw [ht]
    unfold cut Wiener.bracket
    rw [withDensity_congr_ae hw]
  have hV : IsGraph μ 2 r Q.L v := ⟨hv.aestronglyMeasurable,hmass.symm.trans_lt hF.finite⟩
  obtain ⟨hl,G,H,h,hI,hb⟩ := nl_lam_c Q hm hr hv hV (ht ▸ hs) hQ hχ hL hL' hc
  refine ⟨v,hv,hl,G,H,he,?_,h,hI,by rwa [hmass]⟩
  funext x
  apply integral_congr_ae
  filter_upwards [he] with k hk; rw [hk]

end Gsqg.GraphScaleSum
