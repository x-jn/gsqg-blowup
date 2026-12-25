module

public import Gsqg.WienerConvergence

@[expose] public section

/-!
# Composition on the strip by an analytic exterior field

Proposition 3.14(a), including the unit atom, every frequency product
and the absolutely convergent sum. We allow a general coefficient bound
to include the exterior derivatives in part (c).
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Gsqg.CompositionSeries
open Mixed Wiener StarProduct

variable {m : Measure ℝ} [SigmaFinite m]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {ρ : ℝ}
  {Z U V : ℝ → C(Y,ℂ)} {z u v ψ : ℝ → ℝ≥0∞}

/-- Monotonicity of the two-factor convolution, including the integer atoms. -/
theorem star_mono (hm : (m ∗ m) ≪ m) {a b : ℝ → ℝ≥0∞}
    (ha : a ≤ᵐ[m] u) (hb : b ≤ᵐ[m] v) : star m a b ≤ᵐ[m] star m u v := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_star _ _ _)
  intro s hs _
  rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, star_spec hm, star_spec hm]
  exact Measure.map_mono (Measure.prod_mono (withDensity_mono ha) (withDensity_mono hb))
    measurable_add s

/-- Apply the frequency pushforward to the Banach algebra of profiles. -/
theorem product (hm : (m ∗ m) ≪ m) (hU : Integrable U m) (hV : Integrable V m)
    (hu : ∀ᵐ k ∂m, ‖U k‖ₑ ≤ u k) (hv : ∀ᵐ k ∂m, ‖V k‖ₑ ≤ v k) :
    ∃ F : ℝ → C(Y,ℂ), Integrable F m ∧ (∀ x, synth m F x = synth m U x * synth m V x) ∧
      ∀ᵐ k ∂m, ‖F k‖ₑ ≤ star m u v k := by
  obtain ⟨F, hF, hx, hb⟩ := mul_product hm hU hV
  simp only [ofReal_norm] at hb
  exact ⟨F, hF, hx, hb.trans (star_mono hm hu hv)⟩

/-- The analytic series has a constant term, supported at zero frequency. -/
theorem power_zero (hm0 : m {0} = 1) (z : ℝ → ℝ≥0∞) :
    spike (1 : ℝ≥0∞) =ᵐ[m] starPow m z 0 := by
  have hac : Measure.dirac (0 : ℝ) ≪ m := by
    intro s hs
    have h : (0 : ℝ) ∉ s := fun h =>
      one_ne_zero (hm0.symm.trans (measure_mono_null (Set.singleton_subset_iff.mpr h) hs))
    simp [h]
  apply (withDensity_eq_iff_of_sigmaFinite
    (measurable_const.indicator (measurableSet_singleton 0)).aemeasurable
    (measurable_starPow _ _ _).aemeasurable).mp
  change m.withDensity (({0} : Set ℝ).indicator 1) = _
  rw [withDensity_indicator_one (measurableSet_singleton 0), Measure.restrict_singleton,
    hm0, one_smul, starPow, Measure.withDensity_rnDeriv_eq _ _ hac]

/-- A single coefficient, simultaneously for all vertical parameters,
representing the n-th power of the physical graph. -/
theorem power (hm : (m ∗ m) ≪ m) (hm0 : m {0} = 1)
    (hZ : Integrable Z m) (hz : ∀ᵐ k ∂m, ‖Z k‖ₑ ≤ z k) (n : ℕ) :
    ∃ F : ℝ → C(Y,ℂ), Integrable F m ∧ (∀ x, synth m F x = synth m Z x ^ n) ∧
      ∀ᵐ k ∂m, ‖F k‖ₑ ≤ starPow m z n k := by
  induction n with
  | zero =>
    refine ⟨spike 1, integrable_spike hm0 _, ?_, ?_⟩
    · intro x
      rw [pow_zero]
      refine Eq.trans ?_ (integral_spike hm0 _)
      apply integral_congr_ae
      refine ae_of_all _ fun k => ?_
      by_cases hk : k = 0
      · simp [hk]
      · simp [spike_ne _ hk]
    · filter_upwards [power_zero hm0 z] with k hk
      rw [← hk]
      by_cases h : k = 0
      · rw [h, spike_zero, spike_zero, ← ofReal_norm, ENNReal.ofReal_le_one]
        exact (ContinuousMap.norm_le _ zero_le_one).mpr fun y => by simp
      · simp [spike_ne _ h]
  | succ n ih =>
    obtain ⟨U, hU, hx, hu⟩ := ih
    obtain ⟨F, hF, he, hb⟩ := product hm hU hZ hu hz
    exact ⟨F, hF, fun x => by rw [he, hx, pow_succ], hb⟩

/-- A finite coefficient bound can be factored out of the star. -/
theorem star_scale (hm : (m ∗ m) ≪ m) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (u v : ℝ → ℝ≥0∞) :
    star m (fun k => c * u k) v =ᵐ[m] fun k => c * star m u v k := by
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_star _ _ _).aemeasurable
    (measurable_const.fun_mul (measurable_star _ _ _)).aemeasurable).mp
  change m.withDensity (star m (c • u) v) = m.withDensity (c • star m u v)
  rw [star_spec hm, withDensity_smul' c u hc, withDensity_smul c (measurable_star _ _ _),
    star_spec hm, Measure.conv_smul_left]

/-- Power series of nonnegative convolution densities. -/
def series (m : Measure ℝ) (z : ℝ → ℝ≥0∞) (d : ℕ → ℝ≥0∞) (k : ℝ) :=
  ∑' q, d q * starPow m z q k

variable {d : ℕ → ℝ≥0∞} {B : ℝ≥0∞} {A : ℕ → ℝ → C(Y,ℂ)}

/-- Tonelli for all the frequency products before the outer convolution. -/
theorem star_series (hm : (m ∗ m) ≪ m) (ψ z : ℝ → ℝ≥0∞) (d : ℕ → ℝ≥0∞) :
    (fun k => ∑' q, d q * star m ψ (starPow m z q) k) =ᵐ[m] star m ψ (series m z d) := by
  apply (withDensity_eq_iff_of_sigmaFinite
    (Measurable.tsum (f := fun q k => d q * star m ψ (starPow m z q) k)
      fun q => measurable_const.fun_mul (measurable_star _ _ _)).aemeasurable
    (measurable_star _ _ _).aemeasurable).mp
  unfold series
  rw [density_series (fun q => measurable_star m ψ (starPow m z q)) d, star_spec hm,
    density_series (measurable_starPow m z) d,
    Measure.conv, Measure.prod_sum_right, Measure.map_sum measurable_add.aemeasurable]
  refine congrArg Measure.sum (funext fun n => ?_)
  rw [star_spec hm, ← Measure.conv_smul_right]
  rfl

/-- The analytic norm of the entire series. -/
theorem series_bound (hm : (m ∗ m) ≪ m) (hm0 : m {0} = 1) (hρ : 0 ≤ ρ)
    (hs : bracket m ρ z ≤ 1/32) (hd : (∑' q, d q * (1/32)^q) ≤ B) :
    bracket m ρ (series m z d) ≤ B := by
  unfold series
  rw [bracket_series (measurable_starPow m z)]
  refine (tsum_le_tsum fun q => mul_le_mul_right ?_ (d q)).trans hd
  exact (bracket_starPow hm (by simp [hm0]) hρ z q).trans (pow_le_pow_left₀ zero_le hs q)

/-- Construct the actual q-th Taylor term in the mixed Fourier algebra. -/
theorem term (hm : (m ∗ m) ≪ m) (hm0 : m {0} = 1) (hZ : Integrable Z m)
    (hz : ∀ᵐ k ∂m, ‖Z k‖ₑ ≤ z k) (hA : ∀ q, Integrable (A q) m)
    (ha : ∀ q, ∀ᵐ k ∂m, ‖A q k‖ₑ ≤ d q * ψ k)
    (hd : (∑' q, d q * (1/32)^q) ≤ B) (hB : B < ⊤) (q : ℕ) :
    ∃ F : ℝ → C(Y,ℂ), Integrable F m ∧
      (∀ x, synth m F x = synth m (A q) x * synth m Z x ^ q) ∧
      ∀ᵐ k ∂m, ‖F k‖ₑ ≤ d q * star m ψ (starPow m z q) k := by
  have hq : d q ≠ ⊤ := by
    have h := (le_tsum (fun i => d i * (1/32)^i) q).trans_lt (hd.trans_lt hB)
    intro he
    rw [he, ENNReal.top_mul (pow_ne_zero q (by simp [one_div] : (1/32:ℝ≥0∞) ≠ 0))] at h
    exact lt_irrefl _ h
  obtain ⟨U, hU, hx, hu⟩ := power hm hm0 hZ hz q
  obtain ⟨F, hF, he, hb⟩ := product (u := fun k => d q * ψ k) hm (hA q) hU (ha q) hu
  refine ⟨F, hF, fun x => by rw [he, hx], ?_⟩
  filter_upwards [hb, star_scale hm hq ψ (starPow m z q)] with k hk hk'
  exact hk.trans_eq hk'

/-- Discrete and diffuse frequencies are summed with the same absolute
bound. The normal convergence holds before evaluation at any y. -/
theorem compose_hasSum (hm : (m ∗ m) ≪ m) (hm0 : m {0} = 1) (hρ : 0 ≤ ρ)
    (hZ : Integrable Z m) (hz : ∀ᵐ k ∂m, ‖Z k‖ₑ ≤ z k) (hs : bracket m ρ z ≤ 1/32)
    (hA : ∀ q, Integrable (A q) m) (ha : ∀ q, ∀ᵐ k ∂m, ‖A q k‖ₑ ≤ d q * ψ k)
    (hψ : bracket m ρ ψ < ⊤) (hd : (∑' q, d q * (1/32)^q) ≤ B) (hB : B < ⊤) :
    ∃ F : ℝ → C(Y,ℂ), Integrable F m ∧
      (∀ x, HasSum (fun q => synth m (A q) x * synth m Z x ^ q) (synth m F x)) ∧
      (∀ᵐ k ∂m, ‖F k‖ₑ ≤ star m ψ (series m z d) k) ∧
      bracket m ρ (fun k => ‖F k‖ₑ) ≤ B * bracket m ρ ψ := by
  choose T hT hx hb using term hm hm0 hZ hz hA ha hd hB
  have hl : bracket m ρ (star m ψ (series m z d)) ≤ B * bracket m ρ ψ := by
    rw [mul_comm B]
    exact (bracket_star hm hρ _ _).trans (mul_le_mul_right (series_bound hm hm0 hρ hs hd) _)
  have hb' : (fun k => ∑' q, ‖T q k‖ₑ) ≤ᵐ[m] star m ψ (series m z d) := by
    filter_upwards [ae_all_iff.mpr hb, star_series hm ψ z d] with k hk he
    exact (tsum_le_tsum hk).trans_eq he
  have ha' : Absolute m (analytic ρ) T := by
    apply absolute_of_bound (fun q => (hT q).1) (measurable_analytic ρ) _ hb'
    rw [← bracket_eq (measurable_star _ _ _)]
    exact hl.trans_lt (ENNReal.mul_lt_top hB hψ)
  have hF : (fun k => ‖∑' q, T q k‖ₑ) ≤ᵐ[m] star m ψ (series m z d) := by
    filter_upwards [hb'] with k hk
    exact eNorm_tsum_le_tsum_eNorm.trans hk
  have hw := analytic_ge_one hρ
  refine ⟨_, ha'.integrable hw, ?_, hF, (bracket_mono hF ρ).trans hl⟩
  intro x
  simp_rw [← hx]
  rw [ha'.synthesis hw]
  apply Summable.hasSum
  apply Summable.of_norm
  apply tsum_eNorm_ne_top_iff_summable_norm.mp
  refine (lt_of_le_of_lt (tsum_le_tsum fun q => ?_) (ha'.unweighted hw)).ne
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
  apply le_of_eq
  rw [eNorm_eq_iff_norm_eq, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Synthesis as a tsum, useful also for the compositions with exterior
derivatives in (nl:Psii). -/
theorem compose (hm : (m ∗ m) ≪ m) (hm0 : m {0} = 1) (hρ : 0 ≤ ρ)
    (hZ : Integrable Z m) (hz : ∀ᵐ k ∂m, ‖Z k‖ₑ ≤ z k) (hs : bracket m ρ z ≤ 1/32)
    (hA : ∀ q, Integrable (A q) m) (ha : ∀ q, ∀ᵐ k ∂m, ‖A q k‖ₑ ≤ d q * ψ k)
    (hψ : bracket m ρ ψ < ⊤) (hd : (∑' q, d q * (1/32)^q) ≤ B) (hB : B < ⊤) :
    ∃ F : ℝ → C(Y,ℂ), Integrable F m ∧
      (∀ x, synth m F x = ∑' q, synth m (A q) x * synth m Z x ^ q) ∧
      (∀ᵐ k ∂m, ‖F k‖ₑ ≤ star m ψ (series m z d) k) ∧
      bracket m ρ (fun k => ‖F k‖ₑ) ≤ B * bracket m ρ ψ := by
  obtain ⟨F, hF, hx, h⟩ := compose_hasSum hm hm0 hρ hZ hz hs hA ha hψ hd hB
  exact ⟨F, hF, fun x => (hx x).tsum_eq.symm, h⟩

/-- The ratio at the allowed graph size is 5/24, bounded here by 1/2. -/
theorem geometric_bound :
    (∑' q : ℕ, (20/3:ℝ≥0∞)^q * (1/32)^q) ≤ 2 := by
  have hsmall : (20/3:ℝ≥0∞) * (1/32) ≤ 2⁻¹ := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  rw [← ENNReal.tsum_geometric_two]
  refine tsum_le_tsum fun q => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le hsmall q

omit [SigmaFinite m] in
/-- Losing the analytic weight only decreases total mass. -/
theorem unweighted_le (hρ : 0 ≤ ρ) (z : ℝ → ℝ≥0∞) :
    (∫⁻ k, z k ∂m) ≤ bracket m ρ z := by
  have h : (∫⁻ _k : ℝ, 1 ∂m.withDensity z) ≤ bracket m ρ z :=
    lintegral_mono (analytic_ge_one hρ)
  rwa [lintegral_const, one_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

omit [SigmaFinite m] in
theorem integrable_of_bracket {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}
    (hρ : 0 ≤ ρ) (hf : AEStronglyMeasurable f m)
    (h : bracket m ρ (fun k => ‖f k‖ₑ) < ⊤) : Integrable f m :=
  ⟨hf, hasFiniteIntegral_iff_eNorm.mpr ((unweighted_le hρ _).trans_lt h)⟩

omit [SigmaFinite m] in
/-- Uniformly in x and y the argument of the Taylor series stays
strictly inside its disc of convergence. -/
theorem small_graph (hρ : 0 ≤ ρ) (hs : bracket m ρ (fun k => ‖Z k‖ₑ) ≤ 1/32)
    (x : ℝ) (y : Y) : ‖synth m Z x y‖ < 3/20 := by
  have hb : ‖synth m Z x‖ₑ ≤ 1/32 := by
    refine le_trans ?_ ((unweighted_le hρ _).trans hs)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
    apply le_of_eq
    rw [eNorm_eq_iff_norm_eq, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hr : ‖synth m Z x‖ ≤ (1/32:ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/32)).mp
    rw [ofReal_norm, ENNReal.ofReal_div_of_pos (by positivity)]
    simpa using hb
  exact ((synth m Z x).norm_coe_le_norm y).trans_lt (hr.trans_lt (by norm_num))

omit [SigmaFinite m] in
/-- Vertical evaluation commutes with weighted Fourier synthesis. -/
theorem synth_eval (hZ : Integrable Z m) (x : ℝ) (y : Y) :
    synth m Z x y = ∫ k, Complex.exp (↑(k*x) * Complex.I) * Z k y ∂m :=
  (synth_map (ContinuousMap.evalCLM ℂ y) hZ x).symm

omit [SigmaFinite m] in
theorem eval_sum {F : ℝ → C(Y,ℂ)} (hA : ∀ q, Integrable (A q) m)
    (hx : ∀ x, HasSum (fun q => synth m (A q) x * synth m Z x ^ q) (synth m F x))
    (x : ℝ) (y : Y) :
    HasSum (fun q => (∫ k, Complex.exp (↑(k*x) * Complex.I) * A q k y ∂m) *
      (synth m Z x y)^q) (synth m F x y) := by
  simp_rw [← synth_eval (hA _)]
  exact (ContinuousMap.evalCLM ℂ y).hasSum (hx x)

omit [SigmaFinite m] in
theorem integrable_majorant {p : ℝ → ℝ} (hρ : 0 ≤ ρ) (hp : StronglyMeasurable p)
    (hn : ∀ k, 0 ≤ p k) (h : bracket m ρ (fun k => ENNReal.ofReal (p k)) < ⊤) :
    Integrable p m := by
  apply integrable_of_bracket hρ hp.aestronglyMeasurable
  simpa only [← ofReal_norm, Real.norm_of_nonneg (hn _)] using h

/-- Proposition 3.14(a) for a Taylor expansion on arbitrary compact profiles.
The only input concerning the exterior field is its Taylor formula with
the Cauchy coefficient bound. No product density is assumed. -/
theorem analytic_compose {p : ℝ → ℝ} {Ψ : ℝ → Y → ℂ → ℂ}
    (hm : (m ∗ m) ≪ m) (hm0 : m {0} = 1) (hρ : 0 ≤ ρ)
    (hZ : AEStronglyMeasurable Z m) (hs : bracket m ρ (fun k => ‖Z k‖ₑ) ≤ 1/32)
    (hp : StronglyMeasurable p) (hn : ∀ k, 0 ≤ p k)
    (hψ : bracket m ρ (fun k => ENNReal.ofReal (p k)) < ⊤)
    (hA : ∀ q, StronglyMeasurable (A q))
    (ha : ∀ q k, ‖A q k‖ ≤ (20/3:ℝ)^q * p k)
    (ht : Integrable p m → ∀ x y, ∀ {t : ℂ}, ‖t‖ < 3/20 →
      HasSum (fun q => (∫ k, Complex.exp (↑(k*x) * Complex.I) * A q k y ∂m) * t^q)
        (Ψ x y t)) :
    ∃ F : ℝ → C(Y,ℂ), Integrable F m ∧
      (∀ x, HasSum (fun q => synth m (A q) x * synth m Z x ^ q) (synth m F x)) ∧
      (∀ x y, synth m F x y = Ψ x y (synth m Z x y)) ∧
      (∀ᵐ k ∂m, ‖F k‖ₑ ≤ star m (fun r => ENNReal.ofReal (p r))
        (series m (fun r => ‖Z r‖ₑ) (fun q => (20/3)^q)) k) ∧
      bracket m ρ (fun k => ‖F k‖ₑ) ≤ 2 * bracket m ρ (fun k => ENNReal.ofReal (p k)) := by
  have hp' := integrable_majorant hρ hp hn hψ
  have hZ' := integrable_of_bracket hρ hZ (hs.trans_lt (by finiteness))
  have hA' (q) : Integrable (A q) m :=
    (hp'.const_mul ((20/3:ℝ)^q)).mono' (hA q).aestronglyMeasurable (ae_of_all _ (ha q))
  have ha' (q) : ∀ᵐ k ∂m, ‖A q k‖ₑ ≤ (20/3:ℝ≥0∞)^q * ENNReal.ofReal (p k) := by
    refine ae_of_all _ fun k => ?_
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (ha q k)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity)]
    norm_num
  obtain ⟨F, hF, hx, hb⟩ := compose_hasSum (z := fun k => ‖Z k‖ₑ)
    (ψ := fun k => ENNReal.ofReal (p k)) (d := fun q => (20/3)^q) hm hm0 hρ
    hZ' (ae_of_all _ fun _ => le_rfl) hs hA' ha' hψ geometric_bound (by simp)
  exact ⟨F, hF, hx, fun x y => (eval_sum hA' hx x y).unique
    (ht hp' x y (small_graph hρ hs x y)), hb⟩

omit [SigmaFinite m] in
/-- Integrability and analytic size of the exterior Taylor coefficients
from the Cauchy bound. -/
theorem coeff_spec {p : ℝ → ℝ} (hρ : 0 ≤ ρ) (hp : StronglyMeasurable p)
    (hn : ∀ k, 0 ≤ p k) (hψ : bracket m ρ (fun k => ENNReal.ofReal (p k)) < ⊤)
    (hA : ∀ q, StronglyMeasurable (A q))
    (ha : ∀ q k, ‖A q k‖ ≤ (20/3:ℝ)^q * p k) :
    (∀ q, Integrable (A q) m) ∧
    (∀ q, bracket m ρ (fun k => ‖A q k‖ₑ) ≤
      ENNReal.ofReal ((20/3:ℝ)^q) * bracket m ρ (fun k => ENNReal.ofReal (p k))) := by
  have hp' := integrable_majorant hρ hp hn hψ
  refine ⟨fun q => (hp'.const_mul ((20/3:ℝ)^q)).mono' (hA q).aestronglyMeasurable
    (ae_of_all _ (ha q)), ?_⟩
  intro q
  rw [← bracket_smul hp.measurable.ennreal_ofReal]
  refine bracket_mono (ae_of_all _ fun k => ?_) ρ
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (ha q k)

end Gsqg.CompositionSeries
