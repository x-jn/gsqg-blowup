module

public import Gsqg.CompositionCauchy
public import Gsqg.CompositionSeries
public import Gsqg.GraphCoupling
public import Gsqg.TameNorm
public import Gsqg.WienerConvergence

@[expose] public section

/-!
# The common exceptional set and the two norms in nl:N4(b)

The divided difference of the exterior Taylor series is an integrable
profile coefficient. Its sup norm is the single scalar majorant w.
Convolution with the pointwise absolute value of the graph difference is
represented by one continuous profile, so all vertical points share the
exceptional set. This avoids comparing unrelated versions of scalar
Radon–Nikodym derivatives at uncountably many points.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Gsqg.CompositionDifference
open StarProduct Wiener GraphFrequency

variable {m : Measure ℝ} [SigmaFinite m] {ρ : ℝ}
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- A common continuous-in-y version of w ⋆ |Z(·,y)|. -/
structure CommonStar (m : Measure ℝ) (w : ℝ → ℝ≥0∞) (Z : ℝ → C(Y,ℂ))
    (b : ℝ → Y → ℝ≥0∞) : Prop where
  continuous : ∀ k, Continuous (b k)
  version : ∀ y, (fun k => b k y) =ᵐ[m] star m w (fun k => ‖Z k y‖ₑ)

section Common

variable {F G : ℝ → C(Y,ℂ)}

private def mag (f g : C(Y,ℂ)) : C(Y,ℂ) :=
  ⟨fun y => ((‖f‖ * ‖g y‖ : ℝ) : ℂ), by fun_prop⟩

omit [SigmaFinite m] in
private theorem mag_integrable (hF : Integrable F m) (hG : Integrable G m) :
    Integrable (fun z => mag (F z.1) (G z.2)) (m.prod m) := by
  refine hF.op_fst_snd (op := mag) ?_ ⟨1, ?_⟩ hG
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (C(Y,ℂ) × C(Y,ℂ)) × Y =>
      ((‖z.1.1‖ * ‖z.1.2 z.2‖ : ℝ) : ℂ))
    fun_prop
  · intro f g
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
    change ‖((‖f‖ * ‖g y‖ : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖f‖ * ‖g y‖)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (norm_nonneg _)

/-- Product-push on the absolute values with y retained as a parameter.
Evaluation followed by taking real part identifies each scalar density
by testing against arbitrary Borel sets of output frequencies. -/
theorem common_star (hm : (m ∗ m) ≪ m) (hF : Integrable F m) (hG : Integrable G m) :
    ∃ b, CommonStar m (fun k => ‖F k‖ₑ) G b := by
  let M := fun z : ℝ × ℝ => mag (F z.1) (G z.2)
  let S := fun z : ℝ × ℝ => z.1 + z.2
  have hM : Integrable M (m.prod m) := mag_integrable hF hG
  obtain ⟨J,hJ,ht,_⟩ := Push.push (μ := m.prod m) (ν := m) (S := S) measurable_add hm hM
  refine ⟨fun k y => ENNReal.ofReal (J k y).re,
    fun k => ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp (J k).continuous), ?_⟩
  intro y
  let T : C(Y,ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousMap.evalCLM ℂ y).restrictScalars ℝ)
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ k in s, T (J k) ∂m) = ∫ z in S ⁻¹' s, T (M z) ∂m.prod m := by
    let φ := s.indicator (fun _ => (1:ℂ))
    have hφ : Measurable φ := measurable_const.indicator hs
    have hφ' : ∀ k, ‖φ k‖ ≤ 1 := by
      intro k
      by_cases hk : k ∈ s <;> simp [φ, hk]
    have h₁ : (fun k => φ k • J k) = s.indicator J := by
      funext k
      by_cases hk : k ∈ s <;> simp [φ,hk]
    have h₂ : (fun k => φ (S k) • M k) = (S ⁻¹' s).indicator M := by
      funext k
      by_cases hk : S k ∈ s <;> simp [φ,hk]
    have h := ht φ hφ hφ'
    rw [h₁,h₂, integral_indicator ((show Measurable S from measurable_add) hs),
      integral_indicator hs] at h
    rw [T.integral_comp_comm hJ.integrableOn, T.integral_comp_comm hM.integrableOn, h]
  have hpos : ∀ z, 0 ≤ T (M z) := by
    intro z
    exact mul_nonneg (norm_nonneg (F z.1)) (norm_nonneg (G z.2 y))
  have hj := T.integrable_comp hJ
  have hpos' : 0 ≤ᵐ[m] fun k => T (J k) :=
    ae_nonneg_of_forall_setIntegral_nonneg hj (fun s hs _ => by
      rw [he s hs]; exact integral_nonneg hpos)
  apply (withDensity_eq_iff_of_sigmaFinite hj.aemeasurable.ennreal_ofReal
    (measurable_star _ _ _).aemeasurable).mp
  rw [star_spec hm]
  have hgy : Integrable (fun k => G k y) m := (ContinuousMap.evalCLM ℂ y).integrable_comp hG
  ext s hs
  rw [withDensity_apply _ hs, Measure.conv, prod_withDensity₀ hF.1.eNorm hgy.1.eNorm,
    Measure.map_apply measurable_add hs, withDensity_apply _ (measurable_add hs),
    ← ofReal_integral_eq_lintegral_ofReal hj.integrableOn (ae_restrict_of_ae hpos'),
    he s hs, ofReal_integral_eq_lintegral_ofReal (T.integrable_comp hM).integrableOn
      (ae_of_all _ hpos)]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (‖F z.1‖ * ‖G z.2 y‖) = ‖F z.1‖ₑ * ‖G z.2 y‖ₑ
  rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]

variable [TopologicalSpace.SeparableSpace Y]

omit [SigmaFinite m] in
/-- All continuous versions of the majorant satisfy the estimate away
from a single null set for all y. -/
theorem CommonStar.all {H : ℝ → C(Y,ℂ)} {b : ℝ → Y → ℝ≥0∞}
    (h : CommonStar m (fun k => ‖F k‖ₑ) G b)
    (hb : ∀ y, (fun k => ‖H k y‖ₑ) ≤ᵐ[m]
      star m (fun k => ‖F k‖ₑ) (fun k => ‖G k y‖ₑ)) :
    ∀ᵐ k ∂m, ∀ y, ‖H k y‖ₑ ≤ b k y := by
  rcases isEmpty_or_nonempty Y with he | he
  · exact ae_of_all _ fun _ y => isEmptyElim y
  have ht := ae_all_iff.mpr fun i : ℕ =>
    (hb (TopologicalSpace.denseSeq Y i)).trans_eq (h.version _).symm
  filter_upwards [ht] with k hk
  have hc : IsClosed {y | ‖H k y‖ₑ ≤ b k y} :=
    isClosed_le (H k).continuous.eNorm (h.continuous k)
  intro y
  exact closure_minimal (range_subset_iff.mpr hk) hc (TopologicalSpace.denseRange_denseSeq Y y)

end Common

section Norms

open ModeContinuity
variable {E : Set ℝ} [CompactSpace E] {φ : ℝ → ℝ} {q : ℝ → ℂ} {P B : ℝ}
  {F G H : ℝ → C(E,ℂ)}

def energy (φ : ℝ → ℝ) (Z : ℝ → C(E,ℂ)) (k : ℝ) :=
  ENNReal.ofReal (weighted φ (Z k))

private theorem weighted_mul (hw : ProfileWeight φ q E P B) (f g : C(E,ℂ)) :
    weighted φ (f*g) ≤ ‖f‖ * weighted φ g := by
  have he := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).measurableSet
  have h :
      (∫ y in E, (φ y * ‖ext (f*g) y‖)^2) ≤
      ∫ y in E, ‖f‖^2 * (φ y * ‖ext g y‖)^2 := by
    apply setIntegral_mono_on (hw.integrable _).integrableOn
      ((hw.integrable g).const_mul _).integrableOn he
    intro y hy
    rw [ext_apply _ hy, ext_apply _ hy,mul_apply,norm_mul,← mul_pow]
    have hy' := hw.nonneg y
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_left_comm ‖f‖]
    gcongr
    exact f.norm_coe_le_norm _
  rw [integral_const_mul] at h
  unfold weighted
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Both norm inequalities are for the given output H. Fourier uniqueness
identifies the coefficient furnished by the bilinear estimate with H
before applying the common-null-set statement. -/
theorem product_bound (hm : StripMeasure m) (hρ : 0 ≤ ρ)
    (hF : Integrable F m) (hG : Integrable G m) (hH : Integrable H m)
    (he : ∀ x, synth m H x = synth m F x * synth m G x) :
    (∃ b, CommonStar m (fun k => ‖F k‖ₑ) G b ∧
      ∀ᵐ k ∂m, ∀ y, ‖H k y‖ₑ ≤ b k y) ∧
    bracket m ρ (fun k => ‖H k‖ₑ) ≤
      bracket m ρ (fun k => ‖F k‖ₑ) * bracket m ρ (fun k => ‖G k‖ₑ) ∧
    (∀ {φ q P B}, ProfileWeight φ q E P B →
      bracket m ρ (energy φ H) ≤ bracket m ρ (fun k => ‖F k‖ₑ) * bracket m ρ (energy φ G)) := by
  have hac := GraphCoupling.conv hm
  obtain ⟨K,hK,heK,hp⟩ := product hac (ContinuousLinearMap.mul ℂ C(E,ℂ)) hF hG
  have hHK := hm.injective hH hK (funext fun x => (he x).trans (heK x).symm)
  have hs (p : Seminorm ℝ C(E,ℂ)) (hc : Continuous p)
      (h : ∀ f g, p (f*g) ≤ ‖f‖ * p g) :
      (fun k => ENNReal.ofReal (p (H k))) ≤ᵐ[m]
        star m (fun k => ‖F k‖ₑ) (fun k => ENNReal.ofReal (p (G k))) := by
    have hb := hp p hc _ _ hF.1.eNorm
      (hc.comp_aestronglyMeasurable hG.1).aemeasurable.ennreal_ofReal (by
        refine ae_of_all _ fun z => ?_
        rw [← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h (F z.1) (G z.2)))
    filter_upwards [hHK,hb] with k hk hk'
    exact hk.symm ▸ hk'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨b,hb⟩ := common_star hac hF hG
    refine ⟨b,hb,hb.all ?_⟩
    intro y
    let T := ContinuousMap.evalCLM ℝ (M := ℂ) y
    let p := (normSeminorm ℝ ℂ).comp T.toLinearMap
    have hh := hs p (continuous_norm.comp T.continuous) (by
      intro f g
      change ‖(f*g) y‖ ≤ ‖f‖ * ‖g y‖
      rw [mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (norm_nonneg _))
    change (fun k => ENNReal.ofReal ‖H k y‖) ≤ᵐ[m] star m _ (fun k => ENNReal.ofReal ‖G k y‖) at hh
    simpa only [ofReal_norm] using hh
  · have hh := hs (normSeminorm ℝ _) continuous_norm norm_mul_le
    change (fun k => ENNReal.ofReal ‖H k‖) ≤ᵐ[m] star m _ (fun k => ENNReal.ofReal ‖G k‖) at hh
    simp only [ofReal_norm] at hh
    exact (bracket_mono hh ρ).trans (bracket_star hac hρ _ _)
  · intro φ q P B hw
    obtain ⟨p,hp,he⟩ := KernelFrequency.energy_seminorm hw
    have hb := hs p hp (by intro f g; rw [he,he]; exact weighted_mul hw f g)
    simp_rw [he] at hb
    exact (bracket_mono hb ρ).trans (bracket_star hac hρ _ _)

end Norms

section Series

variable {Z W A : ℝ → C(Y,ℂ)} {ε : ℝ≥0∞}

def size (m : Measure ℝ) (ρ : ℝ) (Z : ℝ → C(Y,ℂ)) :=
  bracket m ρ (fun k => ‖Z k‖ₑ)

omit [SigmaFinite m] in
theorem size_add (hZ : Integrable Z m) (hW : Integrable W m) (ρ : ℝ) :
    size m ρ (Z+W) ≤ size m ρ Z + size m ρ W := by
  unfold size
  rw [← TameNorm.bracket_add hZ.1.eNorm hW.1.eNorm]
  exact bracket_mono (ae_of_all _ fun k => eNorm_add_le _ _) _

omit [SigmaFinite m] in
theorem synth_add (hZ : Integrable Z m) (hW : Integrable W m) (x : ℝ) :
    synth m (Z+W) x = synth m Z x + synth m W x := by
  simp only [synth,Pi.add_apply,smul_add]
  exact integral_add (Push.integrable_phase (S := id) hZ measurable_id x)
    (Push.integrable_phase (S := id) hW measurable_id x)

private theorem product_size (hm : (m ∗ m) ≪ m) (hρ : 0 ≤ ρ)
    (hZ : Integrable Z m) (hW : Integrable W m) :
    ∃ H : ℝ → C(Y,ℂ), Integrable H m ∧
      (∀ x, synth m H x = synth m Z x * synth m W x) ∧
      size m ρ H ≤ size m ρ Z * size m ρ W := by
  obtain ⟨H,hH,he,hb⟩ := mul_product hm hZ hW
  simp only [ofReal_norm] at hb
  exact ⟨H,hH,he,(bracket_mono hb ρ).trans (bracket_star hm hρ _ _)⟩

/-- The pair tracks A times the divided power and A times W^n.
No pointwise division by Z-W is used, including at coincident values. -/
theorem divided_term (hm : (m ∗ m) ≪ m) (hρ : 0 ≤ ρ)
    (hA : Integrable A m) (hZ : Integrable Z m) (hW : Integrable W m)
    (hz : size m ρ Z ≤ 1/32) (hw : size m ρ W ≤ 1/32) (n : ℕ) :
    ∃ F T : ℝ → C(Y,ℂ), Integrable F m ∧ Integrable T m ∧
      (∀ x, synth m F x * (synth m Z x - synth m W x) =
        synth m A x * (synth m Z x ^ (n+1) - synth m W x ^ (n+1))) ∧
      (∀ x, synth m T x = synth m A x * synth m W x ^ n) ∧
      size m ρ F ≤ (n+1) * (1/32)^n * size m ρ A ∧
      size m ρ T ≤ (1/32)^n * size m ρ A := by
  induction n with
  | zero => exact ⟨A,A,hA,hA,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨F,T,hF,hT,hdiv,ht,hf,hτ⟩ := ih
    obtain ⟨U,hU,hu,hU'⟩ := product_size hm hρ hF hZ
    obtain ⟨V,hV,hv,hV'⟩ := product_size hm hρ hT hW
    have hvb : size m ρ V ≤ (1/32)^(n+1) * size m ρ A :=
      (hV'.trans (mul_le_mul' hτ hw)).trans_eq (by rw [pow_succ]; ac_rfl)
    refine ⟨U+V,V,hU.add hV,hV,?_,?_,?_,hvb⟩
    · intro x
      rw [synth_add hU hV, hu, hv, ht, add_mul, mul_right_comm (synth m F x), hdiv]
      ring
    · intro x
      rw [hv,ht,pow_succ,mul_assoc]
    · refine (size_add hU hV ρ).trans ((add_le_add (hU'.trans (mul_le_mul' hf hz)) hvb).trans_eq ?_)
      rw [Nat.cast_succ,pow_succ]
      ring

/-- The exact Cauchy majorant is (20/3)(1-5/24)⁻². -/
theorem geometric :
    (∑' n : ℕ, ((n+1 : ℝ≥0∞) * (1/32)^n * ENNReal.ofReal ((20/3:ℝ)^(n+1)))) ≤ 11 := by
  let a := fun n : ℕ => (20/3:ℝ) * ((n+1) * (5/24:ℝ)^n)
  have hs : HasSum a ((20/3:ℝ) * (1 / (1-5/24)^2)) := by
    simpa [a,Nat.choose_one_right] using
      (hasSum_choose_mul_geometric_of_norm_lt_one 1
        (show ‖(5/24:ℝ)‖ < 1 by norm_num)).mul_left (20/3:ℝ)
  have he (n : ℕ) : ENNReal.ofReal (a n) =
      (n+1:ℝ≥0∞) * (1/32)^n * ENNReal.ofReal ((20/3:ℝ)^(n+1)) := by
    have ha : a n = (n+1:ℝ) * (1/32)^n * ((20/3:ℝ)^(n+1)) := by
      unfold a
      rw [pow_succ, show (5/24:ℝ) = 1/32 * (20/3) by norm_num, mul_pow]
      ring
    rw [ha,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  simp_rw [← he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold a; positivity) hs.summable,hs.tsum_eq]
  exact (ENNReal.ofReal_le_ofReal (by norm_num : (20/3:ℝ) * (1 / (1 - 5/24)^2) ≤ 11)).trans
    (by norm_num)

/-- The full divided difference has weighted norm at most 11 ε. The
zero-power term cancels exactly, retaining all horizontal input atoms. -/
theorem divided_series {A : ℕ → ℝ → C(Y,ℂ)}
    (hm : (m ∗ m) ≪ m) (hρ : 0 ≤ ρ) (hε : ε < ⊤)
    (hA : ∀ n, Integrable (A n) m)
    (ha : ∀ n, size m ρ (A n) ≤ ENNReal.ofReal ((20/3:ℝ)^n) * ε)
    (hZ : Integrable Z m) (hW : Integrable W m)
    (hz : size m ρ Z ≤ 1/32) (hw : size m ρ W ≤ 1/32) :
    ∃ D : ℝ → C(Y,ℂ), Integrable D m ∧ size m ρ D ≤ 11 * ε ∧
      ∀ (x : ℝ) (u v : C(Y,ℂ)),
        HasSum (fun n => synth m (A n) x * synth m Z x ^ n) u →
        HasSum (fun n => synth m (A n) x * synth m W x ^ n) v →
        synth m D x * (synth m Z x - synth m W x) = u - v := by
  choose F T hF _hT hdiv _he hbound _htail using (fun n =>
    divided_term hm hρ (hA (n+1)) hZ hW hz hw n)
  have hb : (∑' n, ∫⁻ k, ‖F n k‖ₑ * analytic ρ k ∂m) ≤ 11 * ε := by
    refine le_trans ?_ (mul_le_mul_left geometric ε)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun n => ?_
    rw [← TameNorm.bracket_ae (hF n).1.eNorm,mul_assoc _ (ENNReal.ofReal _) ε]
    exact (hbound n).trans (mul_le_mul_right (ha _) _)
  have hab : Absolute m (analytic ρ) F :=
    ⟨fun n => (hF n).1, hb.trans_lt (ENNReal.mul_lt_top (by norm_num) hε)⟩
  have hi := hab.integrable (analytic_ge_one hρ)
  refine ⟨_,hi,?_,?_⟩
  · rw [size,TameNorm.bracket_ae hi.1.eNorm]
    exact (hab.bound (measurable_analytic _)).trans hb
  intro x u v hu hv
  have hs : Summable (fun n => synth m (F n) x) := by
    apply Summable.of_norm
    apply tsum_eNorm_ne_top_iff_summable_norm.mp
    refine (lt_of_le_of_lt (tsum_le_tsum fun n => ?_) (hab.unweighted (analytic_ge_one hρ))).ne
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
    exact le_of_eq (eNorm_eq_iff_norm_eq.mpr (by
      rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]))
  rw [hab.synthesis (analytic_ge_one hρ)]
  apply (hs.hasSum.mul_right _).unique
  have hd := (hasSum_nat_add_iff' 1).mpr (hu.sub hv)
  simpa only [hdiv, mul_sub, Finset.sum_range_one, pow_zero, mul_one, sub_self, sub_zero] using hd

end Series

section Consequence

open ModeContinuity
variable {E : Set ℝ} [CompactSpace E] {Z W U V : ℝ → C(E,ℂ)} {ε : ℝ≥0∞}

/-- The frequency and norm conclusions for the same two coefficients as
in nl:N4(a). The pointwise scalar bound is a single integrable majorant. -/
structure Difference (m : Measure ℝ) (ρ : ℝ) (ε : ℝ≥0∞)
    (Z W U V : ℝ → C(E,ℂ)) : Prop where
  pointwise : ∃ w : ℝ → ℝ, (∀ k, 0 ≤ w k) ∧ StronglyMeasurable w ∧ Integrable w m ∧
    bracket m ρ (fun k => ENNReal.ofReal (w k)) ≤ 11*ε ∧
    ∃ b, CommonStar m (fun k => ENNReal.ofReal (w k)) (Z-W) b ∧
      ∀ᵐ k ∂m, ∀ y, ‖U k y - V k y‖ₑ ≤ b k y
  sup : size m ρ (U-V) ≤ 11*ε * size m ρ (Z-W)
  vertical : ∀ {φ q P B}, ProfileWeight φ q E P B →
    bracket m ρ (energy φ (U-V)) ≤ 11*ε * bracket m ρ (energy φ (Z-W))

omit [SigmaFinite m] in
private theorem synth_sub (hZ : Integrable Z m) (hW : Integrable W m) (x : ℝ) :
    synth m (Z-W) x = synth m Z x - synth m W x := by
  simp only [synth, Pi.sub_apply, smul_sub]
  exact integral_sub (Push.integrable_phase (S := id) hZ measurable_id x)
    (Push.integrable_phase (S := id) hW measurable_id x)

theorem estimate {A : ℕ → ℝ → C(E,ℂ)}
    (hm : StripMeasure m) (hρ : 0 ≤ ρ) (hε : ε < ⊤)
    (hA : ∀ n, Integrable (A n) m)
    (ha : ∀ n, size m ρ (A n) ≤ ENNReal.ofReal ((20/3:ℝ)^n) * ε)
    (hZ : Integrable Z m) (hW : Integrable W m)
    (hz : size m ρ Z ≤ 1/32) (hw : size m ρ W ≤ 1/32)
    (hU : Integrable U m) (hV : Integrable V m)
    (hu : ∀ x, HasSum (fun n => synth m (A n) x * synth m Z x ^ n) (synth m U x))
    (hv : ∀ x, HasSum (fun n => synth m (A n) x * synth m W x ^ n) (synth m V x)) :
    Difference m ρ ε Z W U V := by
  obtain ⟨D,hD,hsmall,he⟩ := divided_series (GraphCoupling.conv hm) hρ hε hA ha hZ hW hz hw
  let J := hD.1.mk D
  have hj : StronglyMeasurable J := hD.1.stronglyMeasurable_mk
  have hd : J =ᵐ[m] D := hD.1.ae_eq_mk.symm
  have hi : Integrable J m := hD.congr hd.symm
  have hbnd : size m ρ J ≤ 11*ε := by
    refine le_trans (bracket_mono ?_ ρ) hsmall
    filter_upwards [hd] with k hk
    exact le_of_eq (congrArg (fun f => ‖f‖ₑ) hk)
  have hf (x : ℝ) : synth m (U-V) x = synth m J x * synth m (Z-W) x := by
    have hjx : synth m J x = synth m D x := by
      apply integral_congr_ae
      filter_upwards [hd] with k hk
      rw [hk]
    rw [hjx,synth_sub hU hV,synth_sub hZ hW, he x _ _ (hu x) (hv x)]
  obtain ⟨⟨b,hb,hc⟩,hs,ht⟩ := product_bound hm hρ hi (hZ.sub hW) (hU.sub hV) hf
  refine ⟨?_, hs.trans (mul_le_mul_left hbnd _),fun h => (ht h).trans (mul_le_mul_left hbnd _)⟩
  refine ⟨fun k => ‖J k‖,fun _ => norm_nonneg _,hj.norm,hi.norm,?_⟩
  simp only [ofReal_norm]
  exact ⟨hbnd,b,hb,hc⟩

omit [SigmaFinite m] in
theorem size_eq_graph (hZ : Integrable Z m) (ρ L : ℝ) :
    size m ρ Z = AnalyticGraph.mass m 0 ρ L Z := by
  rw [AnalyticGraph.mass_bracket hZ.1]
  simp [size]

omit [SigmaFinite m] in
/-- The norm estimates use finite right sides on the actual space in §3.
In particular the second norm has the full L² weight |p| on both bands. -/
theorem Difference.front {e : ℝ} {p : ℝ → ℝ}
    (h : Difference m ρ ε Z W U V) (hp : KernelProfile.Signed e p)
    (hE : E = ModeLeibniz.profile e) (hε : ε < ⊤)
    (hZ : Integrable Z m) (hW : Integrable W m)
    (hz : size m ρ Z ≤ 1/32) (hw : size m ρ W ≤ 1/32) :
    let φ := fun y => Real.sqrt |p y|
    size m ρ (U-V) ≤ 11 * ε * size m ρ (Z-W) ∧ 11 * ε * size m ρ (Z-W) < ⊤ ∧
    bracket m ρ (energy φ (U-V)) ≤ 11 * ε * bracket m ρ (energy φ (Z-W)) ∧
      11 * ε * bracket m ρ (energy φ (Z-W)) < ⊤ := by
  have hdiff : size m ρ (Z-W) < ⊤ := by
    rw [sub_eq_add_neg]
    have hneg : size m ρ (-W) = size m ρ W := by simp [size]
    refine (size_add hZ hW.neg ρ).trans_lt ?_
    rw [hneg]
    exact (add_le_add hz hw).trans_lt (by finiteness)
  have hφ := hp.profile_weight hE (Nat.zero_le 1)
  have he := ENNReal.mul_lt_top (show (11:ℝ≥0∞) < ⊤ by norm_num) hε
  refine ⟨h.sup, ENNReal.mul_lt_top he hdiff, h.vertical hφ, ENNReal.mul_lt_top he ?_⟩
  let c := ENNReal.ofReal (Real.sqrt (volume.real E) * hp.rootNorm E)
  have hb : energy (fun y => Real.sqrt |p y|) (Z-W) ≤ᵐ[m]
      (fun k => c * ‖(Z-W) k‖ₑ) := by
    refine ae_of_all _ fun k => ?_
    have ht := ENNReal.ofReal_le_ofReal (KernelFrequency.energy_bound hφ ((Z-W) k))
    rw [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm] at ht
    exact ht
  refine (bracket_mono hb ρ).trans_lt ?_
  have hmeas := (hZ.sub hW).1.eNorm
  rw [TameNorm.bracket_ae (aemeasurable_const.fun_mul hmeas)]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top, ← TameNorm.bracket_ae hmeas]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiff

omit [SigmaFinite m] [CompactSpace E] in
theorem CommonStar.unique {w : ℝ → ℝ≥0∞} {b c : ℝ → E → ℝ≥0∞}
    (hb : CommonStar m w Z b) (hc : CommonStar m w Z c) :
    ∀ᵐ k ∂m, ∀ y, b k y = c k y := by
  rcases isEmpty_or_nonempty E with he | he
  · exact ae_of_all _ fun _ y => isEmptyElim y
  have ht := ae_all_iff.mpr fun i : ℕ =>
    (hb.version (TopologicalSpace.denseSeq E i)).trans (hc.version _).symm
  filter_upwards [ht] with k hk
  intro y
  exact closure_minimal (range_subset_iff.mpr hk)
    (isClosed_eq (hb.continuous k) (hc.continuous k)) (TopologicalSpace.denseRange_denseSeq E y)

end Consequence

section Exterior

open ModeLeibniz (profile)
open Gsqg.CompositionSeries
open scoped Gsqg.CompositionCauchy

variable {e : ℝ} {Z W : ℝ → C(profile e,ℂ)}

/-- One output with the physical evaluation, the full Taylor identity,
the frequency majorant of nl:N4(a), and the norm estimate. -/
structure Composed (P : CompositionCauchy.Field) (he : e ≤ 1/10)
    (m : Measure ℝ) (ρ : ℝ) (Z U : ℝ → C(profile e,ℂ)) : Prop where
  integrable : Integrable U m
  expansion : ∀ x, HasSum (fun n => synth m (P.coeff he n) x * synth m Z x ^ n) (synth m U x)
  value : ∀ x y, synth m U x y = P.value m x ((y:ℂ) + synth m Z x y)
  pointwise : ∀ᵐ k ∂m, ‖U k‖ₑ ≤ star m (fun r => ENNReal.ofReal (P.ψ r))
    (series m (fun r => ‖Z r‖ₑ) (fun n => (20/3)^n)) k
  small : size m ρ U ≤ 2 * bracket m ρ (fun k => ENNReal.ofReal (P.ψ k))

theorem nl_N4a (P : CompositionCauchy.Field) (he : e ≤ 1/10) (hm : StripMeasure m)
    (hρ : 0 ≤ ρ) (hZ : AEStronglyMeasurable Z m)
    (hz : size m ρ Z ≤ 1/32)
    (hψ : bracket m ρ (fun k => ENNReal.ofReal (P.ψ k)) < ⊤) :
    ∃ U, Composed P he m ρ Z U := by
  have hm0 : m {0} = 1 := by
    rcases hm with rfl|⟨N,hN,rfl⟩ <;> simp
  obtain ⟨U,hU,hu,heq,hb,hs⟩ := analytic_compose
    (Ψ := fun x (y : profile e) t => P.value m x ((y:ℂ) + t))
    (GraphCoupling.conv hm) hm0 hρ hZ hz P.ψ_measurable P.ψ_nonneg hψ
    (P.coeff_measurable he) (P.coeff_bound he) (fun hi => P.taylor hi he)
  exact ⟨U,hU,hu,heq,hb,hs⟩

/-- Proposition 3.14(b) on both frequency measures of §3, for the actual
exterior field on the two discs and the same outputs as part (a). -/
theorem nl_N4b (P : CompositionCauchy.Field) (he : e ≤ 1/10) (hm : StripMeasure m)
    (hρ : 0 ≤ ρ) (hZ : AEStronglyMeasurable Z m) (hW : AEStronglyMeasurable W m)
    (hz : size m ρ Z ≤ 1/32) (hw : size m ρ W ≤ 1/32)
    (hψ : bracket m ρ (fun k => ENNReal.ofReal (P.ψ k)) < ⊤) :
    ∃ U V, Composed P he m ρ Z U ∧ Composed P he m ρ W V ∧
      Difference m ρ (bracket m ρ (fun k => ENNReal.ofReal (P.ψ k))) Z W U V := by
  obtain ⟨U,hU⟩ := nl_N4a P he hm hρ hZ hz hψ
  obtain ⟨V,hV⟩ := nl_N4a P he hm hρ hW hw hψ
  obtain ⟨hA,ha⟩ := coeff_spec hρ P.ψ_measurable P.ψ_nonneg hψ
    (P.coeff_measurable he) (P.coeff_bound he)
  have hZ' := integrable_of_bracket hρ hZ (hz.trans_lt (by finiteness))
  have hW' := integrable_of_bracket hρ hW (hw.trans_lt (by finiteness))
  exact ⟨U,V,hU,hV,estimate hm hρ hψ hA ha hZ' hW' hz hw hU.integrable hV.integrable
    hU.expansion hV.expansion⟩

end Exterior


section Explicit

open Mixed

variable {E : Set ℝ} [CompactSpace E] {Z : ℝ → C(E,ℂ)} {w : ℝ → ℝ≥0∞}

omit [CompactSpace E] in
private theorem eval_measurable (hZ : StronglyMeasurable Z) (y : E) :
    Measurable (fun k => ‖Z k y‖ₑ) :=
  ((ContinuousMap.evalCLM ℂ y).continuous.comp_stronglyMeasurable hZ).measurable.eNorm

omit [CompactSpace E] in
private theorem continuous_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : E → X → ℝ≥0∞} (M : X → ℝ≥0∞) (hM : (∫⁻ a, M a ∂μ) ≠ ⊤)
    (hm : ∀ y, Measurable (F y)) (hb : ∀ y a, F y a ≤ M a)
    (hc : ∀ a, Continuous (fun y => F y a)) :
    Continuous (fun y => ∫⁻ a, F y a ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact tendsto_lintegral_filter_of_dominated_convergence M
    (Eventually.of_forall hm) (Eventually.of_forall fun z => ae_of_all _ (hb z))
    hM (ae_of_all _ fun a => (hc a).continuousAt)

private theorem continuous_explicit (hw : Measurable w) (hf : ∀ k, w k ≠ ⊤)
    (hZ : StronglyMeasurable Z) {k : ℝ} (hk : k ∉ range integers)
    (hfin : Star.explicitStar w (fun a => ‖Z a‖ₑ) k < ⊤) :
    Continuous (fun y => Star.explicitStar w (fun a => ‖Z a y‖ₑ) k) := by
  have hle (a : ℝ) (y : E) : ‖Z a y‖ₑ ≤ ‖Z a‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((Z a).norm_coe_le_norm _)
  rw [Star.explicitStar_off_grid _ _ hk, ← lintegral_count] at hfin
  simp_rw [Star.explicitStar_off_grid _ _ hk, ← lintegral_count]
  apply Continuous.add
  · refine continuous_integral volume (fun a => w (k-a) * ‖Z a‖ₑ)
      (ne_of_lt (lt_of_le_of_lt le_self_add hfin)) (fun y =>
        (hw.comp (measurable_const.sub measurable_id)).mul (eval_measurable hZ y))
      (fun y a => mul_le_mul_right (hle a y) _) ?_
    exact fun a => (ENNReal.continuous_const_mul (hf _)).comp (Z a).continuous.eNorm
  · refine continuous_integral Measure.count
      (fun i : ℤ => w (k-i) * ‖Z i‖ₑ + w i * ‖Z (k-i)‖ₑ)
      (ne_of_lt (lt_of_le_of_lt le_add_self hfin))
      (fun _ => measurable_of_countable _) ?_ ?_
    · exact fun y i => add_le_add (mul_le_mul_right (hle i y) _)
        (mul_le_mul_right (hle (k-i) y) _)
    · exact fun i => ((ENNReal.continuous_const_mul (hf _)).comp
          (Z i).continuous.eNorm).add
        ((ENNReal.continuous_const_mul (hf _)).comp (Z (k-i)).continuous.eNorm)

/-- The common version agrees simultaneously with the literal formula
(nl:star) for strongly measurable input coefficients. On the lattice the
agreement holds at every atom. Off the lattice the sum and integral are
continuous in y wherever the corresponding sup-norm majorants are finite. -/
theorem CommonStar.explicit {b : ℝ → E → ℝ≥0∞} (h : CommonStar mixed w Z b)
    (hw : Measurable w) (hf : ∀ k, w k ≠ ⊤) (hi : (∫⁻ k, w k ∂mixed) ≠ ⊤)
    (hZ : StronglyMeasurable Z) (hzi : Integrable Z mixed) :
    ∀ᵐ k ∂mixed, ∀ y, b k y = Star.explicitStar w (fun a => ‖Z a y‖ₑ) k := by
  have he (y : E) : ∀ᵐ k ∂mixed, b k y = Star.explicitStar w (fun a => ‖Z a y‖ₑ) k :=
    (h.version y).trans (Star.nl_star hw (eval_measurable hZ y))
  let g := fun a => ‖Z a‖ₑ
  have hg : Measurable g := hZ.measurable.eNorm
  have hf' : IsFiniteMeasure (mixed.withDensity w) :=
    isFiniteMeasure_withDensity_iff.mpr hi
  have hg' : IsFiniteMeasure (mixed.withDensity g) :=
    isFiniteMeasure_withDensity_iff.mpr (hasFiniteIntegral_iff_eNorm.mp hzi.2).ne
  have hfinite : ∀ᵐ k ∂mixed, Star.explicitStar w g k < ⊤ := by
    apply ae_lt_top (Star.measurable_explicitStar hw hg)
    apply isFiniteMeasure_withDensity_iff.mp
    rw [Star.explicitStar_spec hw hg]
    infer_instance
  rcases isEmpty_or_nonempty E with he' | he'
  · exact ae_of_all _ fun _ y => isEmptyElim y
  have ht := ae_all_iff.mpr fun i : ℕ => he (TopologicalSpace.denseSeq E i)
  filter_upwards [ht,hfinite] with k hk hk'
  intro y
  by_cases hki : k ∈ range integers
  · obtain ⟨n,rfl⟩ := hki
    exact (ae_mixed_iff.mp (he y)).2 n
  exact closure_minimal (range_subset_iff.mpr hk)
    (isClosed_eq (h.continuous k) (continuous_explicit hw hf hZ hki hk'))
    (TopologicalSpace.denseRange_denseSeq E y)

variable {W U V : ℝ → C(E,ℂ)} {ε : ℝ≥0∞}

/-- The mixed estimate with the explicit convolution of (nl:star). This
uses the original strong measurability assumption at the input. -/
theorem Difference.mixed_formula (h : Difference mixed ρ ε Z W U V) (hρ : 0 ≤ ρ)
    (hZ : StronglyMeasurable Z) (hW : StronglyMeasurable W)
    (hz : size mixed ρ Z ≤ 1/32) (hw : size mixed ρ W ≤ 1/32) :
    ∃ w : ℝ → ℝ, (∀ k, 0 ≤ w k) ∧ StronglyMeasurable w ∧ Integrable w mixed ∧
      bracket mixed ρ (fun k => ENNReal.ofReal (w k)) ≤ 11 * ε ∧
      ∀ᵐ k ∂mixed, ∀ y, ‖U k y - V k y‖ₑ ≤
        Star.explicitStar (fun t => ENNReal.ofReal (w t)) (fun t => ‖Z t y - W t y‖ₑ) k := by
  obtain ⟨w,hpos,hmeas,hi,hsize,b,hb,hbound⟩ := h.pointwise
  have hZ' := Gsqg.CompositionSeries.integrable_of_bracket hρ hZ.aestronglyMeasurable
    (hz.trans_lt (by finiteness))
  have hW' := Gsqg.CompositionSeries.integrable_of_bracket hρ hW.aestronglyMeasurable
    (hw.trans_lt (by finiteness))
  have hfin : (∫⁻ k, ENNReal.ofReal (w k) ∂mixed) ≠ ⊤ := by
    simpa only [← ofReal_norm,Real.norm_of_nonneg (hpos _)] using
      (hasFiniteIntegral_iff_eNorm.mp hi.2).ne
  have he := hb.explicit hmeas.measurable.ennreal_ofReal
    (fun _ => ENNReal.ofReal_ne_top) hfin (hZ.sub hW) (hZ'.sub hW')
  refine ⟨w,hpos,hmeas,hi,hsize,?_⟩
  filter_upwards [he,hbound] with k hk h
  exact fun y => (h y).trans_eq (hk y)

/-- For the discrete first strip the bound holds at every lattice point,
including zero. All Fourier modes of the exterior field were retained. -/
theorem Difference.first_formula {N : ℕ} {hN : 0 < N}
    (h : Difference (first N hN) ρ ε Z W U V) :
    ∃ w : ℝ → ℝ, (∀ k, 0 ≤ w k) ∧ StronglyMeasurable w ∧ Integrable w (first N hN) ∧
      bracket (first N hN) ρ (fun k => ENNReal.ofReal (w k)) ≤ 11 * ε ∧
      ∀ n : ℤ, ∀ y, ‖U ((n : ℝ)/N) y - V ((n : ℝ)/N) y‖ₑ ≤
        ∑' i : ℤ, ENNReal.ofReal (w ((n:ℝ)/N - (i:ℝ)/N)) *
          ‖Z ((i:ℝ)/N) y - W ((i:ℝ)/N) y‖ₑ := by
  obtain ⟨w,hpos,hmeas,hi,hsize,b,hb,hbound⟩ := h.pointwise
  refine ⟨w,hpos,hmeas,hi,hsize,?_⟩
  intro n y
  exact ((ae_atoms_iff.mp hbound n) y).trans_eq
    ((ae_atoms_iff.mp (hb.version y) n).trans
      (Star.first_strip N hN hmeas.measurable.ennreal_ofReal n))

end Explicit

end Gsqg.CompositionDifference
