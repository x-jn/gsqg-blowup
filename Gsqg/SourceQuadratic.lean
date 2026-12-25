module

public import Gsqg.BackgroundRemainder
public import Gsqg.SourceMajorant
public import Gsqg.SlowContinuous
public import Gsqg.SlowCoefficient
public import Gsqg.VariableBounds

@[expose] public section

/-!
# The weighted quadratic source difference in the strip construction

Allocate the derivative in the integrand before forming the convolution
in (st:N2w), choosing the free slots for each differentiated input.
Both strip measures retain all their atoms.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Gsqg.SourceQuadratic
open Wiener GraphFrequency VerticalJet ModeIntegral AnalyticGraph GraphCoupling
open GraphDerivative GraphLinear ModeCount GraphRemainder
open KernelFrequency GraphSlots
open KernelSeries (density measurable_density)
open GraphLinearJet (space family space_graph)
open TameNorm (remainderInputs)
open StarProduct (synth)

variable {μ : Measure ℝ} [SigmaFinite μ] {ρ : ℝ} {q : ℕ}
    {E : Set ℝ} [CompactSpace E]

def tau₁ (P : Data E) (G : ℝ → Jet E 1) (k : ℝ) :=
  tau P G k * (1+horizontal P.L k)

theorem measurable_tau₁ (P : Data E) {G : ℝ → Jet E 1} (hG : StronglyMeasurable G) :
    Measurable (tau₁ P G) :=
  (measurable_tau P G hG).fun_mul (measurable_const.add (measurable_horizontal _))

theorem weighted_smul (P : Data E) (x : C(E,ℂ)) (a : ℂ) :
    ModeContinuity.weighted (phi P) (a • x) =
    ‖a‖ * ModeContinuity.weighted (phi P) x := by
  unfold ModeContinuity.weighted
  rw [← Real.sqrt_sq (norm_nonneg a),← Real.sqrt_mul (sq_nonneg _),← integral_const_mul]
  apply congrArg Real.sqrt
  refine setIntegral_congr_fun (isCompact_iff_compactSpace.mpr inferInstance).measurableSet ?_
  intro y hy
  dsimp only
  rw [ModeContinuity.ext_apply _ hy, ModeContinuity.ext_apply _ hy,
    smul_apply,norm_smul]
  ring

theorem tau_dX (P : Data E) (G : ℝ → Jet E 1) (k : ℝ) :
    tau P (dX P.L G) k = tau P G k * horizontal P.L k := by
  have h := P.scale
  unfold tau
  rw [dX, map_smul, weighted_smul, norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg h,mul_comm |k|,
    ENNReal.ofReal_mul (by positivity),mul_comm]
  rfl

theorem tau₁_eq (P : Data E) (G : ℝ → Jet E 1) (k : ℝ) :
    tau₁ P G k = tau P G k + tau P (dX P.L G) k := by
  rw [tau₁,mul_add,mul_one,tau_dX]

section Terms
variable (P : Data E) (Q : Family (Fin (q+2)) E 1)
    {D : Index (Fin (q+2)) → ℝ → C(E,ℂ)}
    {U : Fin (q+2) → Index (Fin (q+2)) → ℝ → C(E,ℂ)}
    {G : ℝ → Jet E 1} {σ g : ℝ → ℝ≥0∞} {i : Fin (q+2)}

theorem select_pair (hi : i ≠ 0) (u : Option (Fin (q+2))) :
    ∃ s, Selected 1 (0 : Index (Fin (q+2))) u s ∧ (0 : Fin (q+2)) ∉ s := by
  cases u with
  | none => exact ⟨remaining i,⟨(ModeContinuity.two_free hi.symm).2.2,
      fun _ _ => by simp⟩,fun h => (remaining_iff.mp h).2 rfl⟩
  | some j =>
    by_cases hj : j = 0
    · subst j
      exact ⟨remaining i,⟨(ModeContinuity.two_free hi.symm).2.2,i,hi,rfl,
        fun _ _ => by simp⟩,fun h => (remaining_iff.mp h).2 rfl⟩
    · exact ⟨(univ.erase j).erase 0,⟨(ModeContinuity.two_free hj).2.2,0,Ne.symm hj,rfl,
        fun _ _ => by simp⟩,notMem_erase _ _⟩

def term (D : Index (Fin (q+2)) → ℝ → C(E,ℂ))
    (U : Fin (q+2) → Index (Fin (q+2)) → ℝ → C(E,ℂ))
    (u : Option (Fin (q+2))) :=
  match u with
  | none => D 0
  | some i => U i 0

theorem term_estimate (hm : StripMeasure μ)
    (hp : Q.q = fun t => (P.p t : ℂ))
    (hA : ∀ j, IsGraph μ 1 0 Q.lambda (Q.A j))
    (h : Densities Q μ D U)
    (u : Option (Fin (q+2))) (s : Finset (Fin (q+2)))
    (hs : Selected 1 (0 : Index (Fin (q+2))) u s) :
    KernelFrequency.Estimates (m := fun _ => 1) (input Q.A Q.lambda u) 0 μ s
      Q.lambda Q.α Q.c (P.signed.supNorm E 0) Q.χ (iteratedDeriv 0 Q.q) (term D U u) := by
  have hq : ∀ t, ‖iteratedDeriv 0 Q.q t‖ ≤ P.signed.supNorm E 0 := by
    rw [hp]
    exact P.signed.sup_le P.shape 0
  have hd : (∑ j, (0 : Index (Fin (q+2))) j) ≤ 1 := by simp
  cases u with
  | none =>
    exact all_bounds Q hm hd (h.plain 0 hd)
      (GraphTame.plain_fits Q le_rfl (fun j => GraphSlots.of_full (hA j)) hs) hq
  | some i =>
    exact all_bounds (shifted Q i) hm hd (h.horizontal i 0 hd)
      (GraphTame.shifted_fits Q le_rfl hA hs) hq

theorem input_zero (hL : Q.lambda = P.L) (u : Option (Fin (q+2))) (t : ℝ) :
    tau P (input Q.A Q.lambda u 0) t ≤ tau₁ P (Q.A 0) t := by
  rw [tau₁_eq]
  by_cases hu : u = some 0
  · subst u
    change tau P ((shifted Q 0).A 0) t ≤ _
    rw [shifted_self,hL]
    exact le_add_self
  · rw [input_other _ _ hu]
    exact le_self_add

theorem energy_entry (hm : StripMeasure μ)
    (hα : Q.α = P.α) (hc : Q.c = P.c) (hp : Q.q = fun t => (P.p t : ℂ))
    (hL : Q.lambda = P.L) (hA : ∀ j, IsGraph μ 1 0 Q.lambda (Q.A j))
    (h : Densities Q μ D U) (hi : i ≠ 0) (hσ : Measurable σ) (hg : Measurable g)
    (h₁ : ∀ t, density Q.lambda (Q.A i) t ≤ σ t)
    (hr : ∀ j, j ≠ 0 → j ≠ i → ∀ t, density Q.lambda (Q.A j) t ≤ g t)
    (u : Option (Fin (q+2))) :
    ∀ᵐ k ∂μ, ‖energy P (term D U u k)‖ₑ ≤ energyConstant P * 8^(q+2) *
      sandwich μ σ (starPow μ g q) (tau₁ P (Q.A 0)) k := by
  obtain ⟨s,hs,h₀⟩ := select_pair hi u
  have hE := term_estimate P Q hm hp hA h u s hs
  have hw : ModeContinuity.ProfileWeight (phi P) (iteratedDeriv 0 Q.q) E
      (P.signed.rootNorm E) P.signed.constant := by
    rw [hp]
    exact P.signed.profile_weight P.shape (Nat.zero_le 1)
  let F := fun j t => ENNReal.ofReal
    (energyWeight (m := fun _ => 1) (input Q.A Q.lambda u) 0 s Q.lambda (phi P) 0 j t)
  have hB (j) (hj : j ≠ 0) (t) : F j t ≤ density Q.lambda (Q.A j) t := by
    have hv := ENNReal.ofReal_le_ofReal
      (factor_bound Q.A Q.lambda Q.scale hs (hs.first (by simp) j) t)
    rw [GraphTame.ell_eq Q.A Q.scale] at hv
    simp only [F,energyWeight,hj,↓reduceIte]
    exact hv
  have hZ (t) : F 0 t ≤ tau₁ P (Q.A 0) t := by
    simp only [F,energyWeight,↓reduceIte]
    exact input_zero P Q hL u t
  have hstar := sandwich_bound hm (measurable_tau₁ P (Q.measurable 0)) hσ hg hi hZ
    (fun t => (hB i hi t).trans (h₁ t)) (fun j hj hji t => (hB j hj t).trans (hr j hj hji t))
  filter_upwards [hstar,hE.energy hw h₀] with k hk hu
  rw [energy_eNorm]
  refine hu.trans ?_
  apply mul_le_mul' _ hk
  rw [hα,hc]
  unfold energyConstant
  rw [show P.c * 8^(q+2) * P.signed.constant * P.signed.rootNorm E *
        (∫ r, Multilinear.majorant P.α r ∂Multilinear.strip) =
      P.c * P.signed.constant * P.signed.rootNorm E *
        (∫ r, Multilinear.majorant P.α r ∂Multilinear.strip) * 8^(q+2) by ring,
    ENNReal.ofReal_mul' (by positivity),ENNReal.ofReal_pow (by positivity)]
  simp

theorem energy_child (hm : StripMeasure μ)
    (hα : Q.α = P.α) (hc : Q.c = P.c) (hp : Q.q = fun t => (P.p t : ℂ))
    (hL : Q.lambda = P.L) (hA : ∀ j, IsGraph μ 1 0 Q.lambda (Q.A j))
    (h : Densities Q μ D U) (hG : Realizes Q μ D U G)
    (hi : i ≠ 0) (hσ : Measurable σ) (hg : Measurable g)
    (h₁ : ∀ t, density Q.lambda (Q.A i) t ≤ σ t)
    (hr : ∀ j, j ≠ 0 → j ≠ i → ∀ t, density Q.lambda (Q.A j) t ≤ g t) :
    ∀ᵐ k ∂μ, tau₁ P G k ≤ 2 * energyConstant P * ((q:ℝ≥0∞)+2)^1 * 8^(q+2) *
      sandwich μ σ (starPow μ g q) (tau₁ P (Q.A 0)) k := by
  have hB := ae_all_iff.mpr (energy_entry P Q hm hα hc hp hL hA h hi hσ hg h₁ hr)
  have h0 := hG.plain 0 (by omega)
  have h1 := hG.horizontal 0 (by omega)
  rw [vertical_zero] at h0
  rw [hL,vertical_zero] at h1
  filter_upwards [hB,h0,h1] with k hB h0 h1
  simp only [tau₁_eq,tau,h0,h1,← energy_eNorm]
  let R := energyConstant P * 8^(q+2) * sandwich μ σ (starPow μ g q) (tau₁ P (Q.A 0)) k
  calc
    _ ≤ ∑ u : Option (Fin (q+2)), ‖energy P (term D U u k)‖ₑ := by
      rw [Fintype.sum_option]
      apply add_le_add le_rfl
      simp only [total,linearCombination,one_smul,map_sum,term]
      exact eNorm_sum_le _ _
    _ ≤ ∑ _u : Option (Fin (q+2)), R := Finset.sum_le_sum fun u _ => hB u
    _ = ((q:ℝ≥0∞)+2+1)*R := by simp [nsmul_eq_mul]
    _ ≤ (2*((q:ℝ≥0∞)+2))*R := by
      apply mul_le_mul_left
      rw [two_mul]
      exact add_le_add_right (le_add_left (by norm_num : (1:ℝ≥0∞) ≤ 2)) _
    _ = _ := by unfold R; rw [pow_one]; ac_rfl

end Terms
section Series

variable (P : Data E) (x u v : space μ P.L E)

/-- Any of the representatives from the quadratic telescoping sum obeys
this bound. The frequency multiplier identity needs no extra graph weight. -/
theorem child_weighted (hm : StripMeasure μ) {i : Fin (q+2)} {j : Fin (q+1)}
    {G : ℝ → Jet E 1} (hG : Child P x u v i j G) :
    ∀ᵐ k ∂μ, tau₁ P G k ≤ 2 * energyConstant P * ((q:ℝ≥0∞)+2)^1 * 8^(q+2) *
      sandwich μ (changes P u v) (starPow μ (envelopeInput P x u v) q)
        (tau₁ P (u-v).val) k := by
  let V := remainderInputs x u v i j
  let Q := family P V
  have hA (r) : IsGraph μ 1 0 Q.lambda (Q.A r) := space_graph P.scale (V r)
  obtain ⟨D,U,H,h,hH⟩ := jet_exists Q hm le_rfl hA
  have h0 : Q.A 0 = (u-v).val := congrArg Subtype.val (TameNorm.remainder_zero x u v i j)
  have hb := energy_child P Q hm rfl rfl rfl rfl hA h hH (Fin.succ_ne_zero j)
    (measurable_changes P u v) (measurable_input P x u v)
    (marked P x u v i j).2 (rest P x u v i j)
  rw [h0] at hb
  have he : (fun k => component E 1 0 (G k)) =ᵐ[μ] fun k => component E 1 0 (H k) := by
    apply hm.injective ((component E 1 0).integrable_comp hG.integ)
      ((component E 1 0).integrable_comp hH.integrable)
    funext t
    ext y
    rw [StarProduct.synth_map _ hG.integ,StarProduct.synth_map _ hH.integrable,
      hG.inverse,hH.inverse,GraphLinearJet.form_eq]
  filter_upwards [hb,he] with k hk he
  simp only [tau₁,tau,he] at hk ⊢
  exact hk

theorem weighted_series (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    {F : ∀ q : ℕ, terms q (Jet E 1)}
    (h : ∀ q i j, Child P x u v i j (F q i j))
    (ha : Absolute μ (joint 1 ρ P.L) (fun q => block (F q))) :
    ∀ᵐ k ∂μ, tau₁ P (series F) k ≤ 2 * energyConstant P * polynomial 3 *
      sandwich μ (changes P u v) (envelope μ (envelopeInput P x u v))
        (tau₁ P (u-v).val) k := by
  have hs := (ha.ae_summable (one_le_joint 1 hρ P.L)).mono fun _ hk => hk.of_norm
  let V := (energy P).comp ((component E 1 0).restrictScalars ℝ)
  have hv (a : Jet E 1) : ‖V a‖ₑ = ENNReal.ofReal
      (ModeContinuity.weighted (phi P) (component E 1 0 a)) := energy_eNorm P _
  have hb := collected hm V (fun k => 1+horizontal P.L k)
    (F := F) (K := 2 * energyConstant P) (d := 1) (σ := changes P u v)
    (g := envelopeInput P x u v) (z := tau₁ P (u-v).val) (fun q i j => by
      simpa only [hv,tau₁,tau] using! child_weighted P x u v hm (h q i j))
  simpa only [hv,tau₁,tau] using! evaluated V (fun k => 1+horizontal P.L k) hs hb

/-- (st:N2w), with the very same horizontal coefficient in the full
mixed C¹ estimate, including the discrete frequencies. -/
theorem st_N2w (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hg : bracket μ ρ (envelopeInput P x u v) ≤ 1/32) :
    ∃ G : ℝ → Jet E 1, IsGraph μ 1 ρ P.L G ∧
      (∀ t (y : E), HasSum (fun q => residualTerm P x u v q t y)
        (component E 1 0 (synth μ G t) y)) ∧ GraphRemainder.Estimates P x u v G ∧
      ∀ᵐ k ∂μ, tau₁ P G k ≤ 2 * energyConstant P * polynomial 3 *
        sandwich μ (changes P u v) (envelope μ (envelopeInput P x u v))
          (tau₁ P (u-v).val) k := by
  choose F hF using fun (q : ℕ) (i : Fin (q+2)) (j : Fin (q+1)) => child P x u v i j hm
  have ha := total_absolute P x u v hm hρ hF hg
  exact ⟨series F,KernelSeries.sum_graph ha hρ,inverse_series P x u v hρ hF ha,
    estimates P x u v hm hρ hF ha, weighted_series P x u v hm hρ hF ha⟩

end Series

section Global

/-- Identification by the physical inverse transform transfers all the
bounds to any integrable representative. -/
theorem identify (P : Data E) (x u v : space μ P.L E)
    {G : ℝ → Jet E 1} (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hg : bracket μ ρ (envelopeInput P x u v) ≤ 1/32)
    (hG : Integrable G μ)
    (hs : ∀ t (y : E), HasSum (fun q => residualTerm P x u v q t y)
      (component E 1 0 (synth μ G t) y)) :
    (∀ᵐ k ∂μ, tau₁ P G k ≤ 2 * energyConstant P * polynomial 3 *
        sandwich μ (changes P u v) (envelope μ (envelopeInput P x u v))
          (tau₁ P (u-v).val) k) ∧
    (∀ᵐ k ∂μ, density P.L G k ≤ kernelCost P * polynomial 4 *
      sandwich μ (changes P u v) (envelope μ (envelopeInput P x u v))
        (density P.L (u-v).val) k) := by
  obtain ⟨F,hF,hf,had,hb⟩ := st_N2w P x u v hm hρ hg
  have hloc : LocalPieces E := by
    rw [P.shape,ModeLeibniz.profile,Set.union_comm]
    unfold ModeLeibniz.plus ModeLeibniz.minus
    exact localPieces_two_intervals (by linarith [P.signed.small.2])
  have huniq : UniqueDiffOn ℝ E := by rw [P.shape]; exact ModeLeibniz.unique P.signed.small.1
  have he := BackgroundRemainder.jet_unique hm hloc huniq hG (hF.integrable hρ)
    (fun t y => (hs t y).unique (hf t y))
  constructor
  · filter_upwards [he,hb] with k he hk
    simpa only [tau₁,tau,he] using! hk
  · filter_upwards [he,had.full] with k he hk
    simpa only [density,he] using! hk

variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T]

/-- Time supremum with the frequency moment outside and both time
weights inside. It applies to each interval separately. -/
def weightedSup (A ρ : T → ℝ) (F : ℝ → C(T, ℝ)) (k : ℝ) :=
  ⨆ t, ENNReal.ofReal (F k t) * Push.radiusWeight ((A t)⁻¹) (ρ t) k

omit [SigmaFinite μ] in
theorem sup_bound (A ρ : T → ℝ) (F : ℝ → C(T, ℝ))
    (U : ℝ → ℝ≥0∞) (hU : Measurable U)
    (h : ∀ t, ∀ᵐ k ∂μ, (1+‖k‖ₑ) *
        (ENNReal.ofReal (F k t) * Push.radiusWeight ((A t)⁻¹) (ρ t) k) ≤ U k) :
    (∫⁻ k, (1+‖k‖ₑ) * weightedSup A ρ F k ∂μ) ≤ bracket μ 0 U := by
  let W := fun k : ℝ => (1+‖k‖) • F k
  have he (t : T) (k : ℝ) :
      ENNReal.ofReal (W k t) * Push.radiusWeight ((A t)⁻¹) (ρ t) k =
        (1+‖k‖ₑ) * (ENNReal.ofReal (F k t) * Push.radiusWeight ((A t)⁻¹) (ρ t) k) := by
    simp only [W, smul_apply,smul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
      (norm_nonneg _),ofReal_norm,ENNReal.ofReal_one,mul_assoc]
  have hh := Push.simultaneous_weights (m := μ) (fun t => (A t)⁻¹) ρ (F := W) (B := U)
    (fun t => (h t).mono fun k hk => (he t k).trans_le hk)
  rw [bracket_eq hU]
  apply lintegral_mono_ae
  filter_upwards [hh] with k hk
  simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one,weightedSup]
  rw [ENNReal.mul_iSup]
  exact iSup_le fun t => (he t k).symm.trans_le (hk t)

theorem conversion {L D : ℝ} (hL : 0 ≤ L) (hD : 1 ≤ D) (ht : 1 ≤ D*L) (k : ℝ) :
    1+‖k‖ₑ ≤ ENNReal.ofReal D * (1 + horizontal L k) := by
  have h : 0 ≤ D := zero_le_one.trans hD
  rw [← ofReal_norm,Real.norm_eq_abs,← ENNReal.ofReal_one, Wiener.horizontal,
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_mul h]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add,mul_one,← mul_assoc]
  exact add_le_add hD (le_mul_of_one_le_left (abs_nonneg _) ht)

theorem normalize {L D A ρ k : ℝ} {V H U : ℝ≥0∞}
    (hL : 0 ≤ L) (hD : 1 ≤ D) (ht : 1 ≤ D*L) (hA : 0 < A)
    (h : analytic ρ k * (V * (1 + horizontal L k)) ≤ ENNReal.ofReal A * H * U) :
    (1+‖k‖ₑ) * (V * Push.radiusWeight A⁻¹ ρ k) ≤ ENNReal.ofReal D * H * U := by
  have he : Push.radiusWeight A⁻¹ ρ k =
      ENNReal.ofReal A⁻¹ * analytic ρ k := ENNReal.ofReal_mul (by positivity)
  rw [he]
  refine (mul_le_mul_left (conversion hL hD ht k) _).trans ?_
  rw [show ENNReal.ofReal D * (1+horizontal L k) * (V *
      (ENNReal.ofReal A⁻¹ * analytic ρ k)) =
    ENNReal.ofReal D * (ENNReal.ofReal A⁻¹ * (analytic ρ k * (V * (1+horizontal L k))))
    by ac_rfl]
  refine (mul_le_mul_right (mul_le_mul_right h _) _).trans_eq ?_
  rw [← mul_assoc (ENNReal.ofReal A⁻¹),← mul_assoc (ENNReal.ofReal A⁻¹),
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hA.ne',ENNReal.ofReal_one,one_mul]
  ac_rfl

open SourceMajorant

/-- The sup norm in time is taken at each output frequency and only
then integrated. The factors A,B may include arbitrary scale-dependent
weights, with no continuity required at a joining point. -/
theorem convolution_estimate (hm : StripMeasure μ)
    {D : ℝ} {L R A : T → ℝ} {Y Z : T → ℝ≥0∞}
    {v g z : T → Profile} {V U H : Profile} {K : T → ℝ≥0∞} {C : ℝ≥0∞}
    {F : ℝ → C(T, ℝ)}
    (hD : 1 ≤ D) (hL : ∀ t, 0 ≤ L t) (hl : ∀ t, 1 ≤ D*L t)
    (hr : ∀ t, 0 ≤ R t) (ha : ∀ t, 0 < A t)
    (hcost : ∀ t, K t * Y t * Z t ≤ ENNReal.ofReal (A t) * C)
    (hs : bracket μ 0 U ≤ 1/32)
    (h₁ : ∀ t, Scaled μ (R t) (v t) (Y t) V)
    (h₂ : ∀ t, Scaled μ (R t) (g t) 1 U)
    (h₃ : ∀ t, Scaled μ (R t) (z t) (Z t) H)
    (hb : ∀ t, ∀ᵐ k ∂μ, ENNReal.ofReal (F k t) * (1+horizontal (L t) k) ≤
      K t * sandwich μ (v t) (envelope μ (g t)) (z t) k) :
    moment μ (weightedSup A R F) ≤ ENNReal.ofReal D * C *
      (2 * bracket μ 0 V * bracket μ 0 H) := by
  let W := sandwich μ V (envelope μ U) H
  have hw : Measurable W := measurable_sandwich _ _ _ _
  refine (sup_bound A R F (fun k => ENNReal.ofReal D * C * W k)
    (measurable_const.fun_mul hw) ?_).trans ?_
  swap
  · rw [bracket_smul hw]
    exact mul_le_mul_right (bracket_sandwich (conv hm) (zero hm) le_rfl hs V H) _
  intro t
  have ht := (h₁ t).three ((h₂ t).series hm (hr t)) (h₃ t) hm (hr t)
  filter_upwards [ht.bound,hb t] with k hk hb
  refine normalize (hL t) hD (hl t) (ha t) ?_
  refine (mul_le_mul_right hb _).trans ?_
  rw [mul_left_comm]
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_one] at hk
  refine (mul_le_mul_right hk _).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_left (hcost t) _

omit [SigmaFinite μ] in
theorem same_time {g h : Profile} (hg : Scaled μ ρ g 1 h) :
    bracket μ ρ g ≤ bracket μ 0 h := by
  rw [bracket_eq hg.left,bracket_eq hg.right]
  apply lintegral_mono_ae
  filter_upwards [hg.bound] with k hk
  simp only [Pi.mul_apply,one_smul] at hk
  simpa only [analytic,zero_mul,mul_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one,
    mul_comm] using hk

/-- A time path of actual coefficients of the quadratic residual.
The kernel may vary with time, retaining its physical profile. -/
structure Path (μ : Measure ℝ) [SigmaFinite μ] (P : T → Data E) where
  base : Data E
  fixed : ∀ t, (P t).p = base.p
  x : ∀ t, space μ (P t).L E
  u : ∀ t, space μ (P t).L E
  v : ∀ t, space μ (P t).L E
  coeff : ℝ → C(T,Jet E 1)
  integrable : ∀ t, Integrable (fun k => coeff k t) μ
  identity : ∀ t r (y : E), HasSum
    (fun q => residualTerm (P t) (x t) (u t) (v t) q r y)
    (component E 1 0 (synth μ (fun k => coeff k t) r) y)

variable {P : T → Data E}

def Path.energyPath (p : Path μ P) (k : ℝ) : C(T,ℝ) :=
  ⟨fun t => ‖energy p.base (component E 1 0 (p.coeff k t))‖,
    ((energy p.base).continuous.comp ((component E 1 0).continuous.comp
      (p.coeff k).continuous)).norm⟩

def Path.jetPath (p : Path μ P) (k : ℝ) : C(T,ℝ) :=
  ⟨fun t => ‖p.coeff k t‖, (p.coeff k).continuous.norm⟩

/-- Quadratic estimates with individually variable normalizations.
Use B = w Λ₁ w and A = (w Λ₁)² to get the two displayed bounds for J.
The same estimates with B = w₂ and A = w₂ Λ₀ absorb the powers into
the output constants. On I take A = ωₑ for the jet estimate. -/
theorem Path.T₃ (p : Path μ P) (hm : StripMeasure μ)
    {D : ℝ} {R A B : T → ℝ} {Y Z : T → ℝ≥0∞}
    {V U H M : Profile} {C₁ C₂ : ℝ≥0∞}
    (hD : 1 ≤ D) (hl : ∀ t, 1 ≤ D*(P t).L)
    (hr : ∀ t, 0 ≤ R t) (ha : ∀ t, 0 < A t) (hb : ∀ t, 0 < B t)
    (hC₁ : ∀ t, 2 * energyConstant (P t) * polynomial 3 * Y t * Z t ≤
      ENNReal.ofReal (B t) * C₁)
    (hC₂ : ∀ t, kernelCost (P t) * polynomial 4 * Y t * Y t ≤
      ENNReal.ofReal (A t) * C₂)
    (hs : bracket μ 0 U ≤ 1/32)
    (h₁ : ∀ t, Scaled μ (R t) (changes (P t) (p.u t) (p.v t)) (Y t) V)
    (h₂ : ∀ t, Scaled μ (R t) (envelopeInput (P t) (p.x t) (p.u t) (p.v t)) 1 U)
    (h₃ : ∀ t, Scaled μ (R t) (tau₁ (P t) (p.u t-p.v t).val) (Z t) H)
    (h₄ : ∀ t, Scaled μ (R t) (density (P t).L (p.u t-p.v t).val) (Y t) M) :
    moment μ (weightedSup B R p.energyPath) ≤ ENNReal.ofReal D * C₁ *
      (2 * bracket μ 0 V * bracket μ 0 H) ∧
    moment μ (weightedSup A R p.jetPath) ≤ ENNReal.ofReal D * C₂ *
      (2 * bracket μ 0 V * bracket μ 0 M) := by
  have hi (t) := identify (P t) (p.x t) (p.u t) (p.v t) hm (hr t)
    ((same_time (h₂ t)).trans hs) (p.integrable t) (p.identity t)
  constructor
  · apply convolution_estimate hm hD (fun t => (P t).scale) hl hr hb hC₁ hs h₁ h₂ h₃
    intro t
    filter_upwards [(hi t).1] with k hk
    change ENNReal.ofReal ‖energy p.base (component E 1 0 (p.coeff k t))‖ * _ ≤ _
    rw [ofReal_norm,energy_eNorm]
    have he : phi (P t) = phi p.base := by funext y; rw [phi,phi,p.fixed]
    simp only [tau₁,tau,he] at hk ⊢
    exact hk
  · apply convolution_estimate hm hD (fun t => (P t).scale) hl hr ha hC₂ hs h₁ h₂ h₄
    intro t
    filter_upwards [(hi t).2] with k hk
    change ENNReal.ofReal ‖p.coeff k t‖ * _ ≤ _
    rw [ofReal_norm]
    exact hk

end Global

section ContinuousPaths

variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [T2Space T] [CompactSpace T]
    {n : ℕ} {α c : ℝ} {χ : ℝ → ℝ} {p : ℝ → ℂ} {g : ℝ → ℝ}

theorem measurable_paths {X Y : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup Y] [SecondCountableTopology Y] {F : X → C(T,Y)}
    (h : ∀ t : T, AEStronglyMeasurable (fun k => F k t) ν) :
    AEStronglyMeasurable F ν := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  refine (NullMeasurable.aemeasurable ?_).aestronglyMeasurable
  change Measurable (show NullMeasurableSpace X ν → C(T,Y) from F)
  exact ContinuousMap.measurable_iff_eval.mpr
    (fun t => (h t).aemeasurable.nullMeasurable.measurable')

set_option maxHeartbeats 500000 in
theorem pushing {X : Type*} {Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {ν : Measure Ω} [SigmaFinite ν]
    {S : Ω → ℝ} (hS : Measurable S) (hac : ν.map S ≪ μ)
    {M : Ω → X} (hi : Integrable M ν) :
    ∃ G : ℝ → X, Integrable G μ ∧ (∫ k, ‖G k‖ ∂μ) ≤ (∫ k, ‖M k‖ ∂ν) ∧
      ∀ x, synth μ G x = ∫ k, Complex.exp (↑(S k*x)*Complex.I) • M k ∂ν := by
  obtain ⟨G,hG,ht,hbG⟩ := Push.push hS hac hi
  refine ⟨G,hG,?_,?_⟩
  · have h := hbG (normSeminorm ℝ _) continuous_norm Set.univ MeasurableSet.univ
    simpa only [Set.preimage_univ,setIntegral_univ,coe_normSeminorm] using h
  intro x
  let φ := fun r : ℝ => Complex.exp (↑(r*x)*Complex.I)
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hb (r : ℝ) : ‖φ r‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I (r*x)).le
  exact (ht φ hφ hb).symm

theorem product_mass (n : ℕ) (g : ℝ → ℝ) (C : ℝ) :
    (∫ k : Fin n → ℝ, C * ∏ i, g (k i) ∂Measure.pi (fun _ : Fin n => μ)) =
      C * (∫ k, g k ∂μ)^n := by
  rw [integral_const_mul,integral_fintype_prod_eq_pow g,Fintype.card_fin]

theorem push_major {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hm : StripMeasure μ) {M : (Fin n → ℝ) → X}
    (hM : AEStronglyMeasurable M (Measure.pi (fun _ : Fin n => μ)))
    (hg : Integrable g μ) {C : ℝ}
    (hb : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => μ), ‖M k‖ ≤ C * ∏ i, g (k i)) :
    ∃ G : ℝ → X, Integrable G μ ∧ Integrable M (Measure.pi (fun _ : Fin n => μ)) ∧
      (∫ k, ‖G k‖ ∂μ) ≤ C * (∫ k, g k ∂μ)^n ∧
      ∀ x, synth μ G x = ∫ k, Complex.exp (↑((∑ i, k i)*x)*Complex.I) • M k
        ∂Measure.pi (fun _ : Fin n => μ) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hb' : Integrable (fun k : Fin n → ℝ => C * ∏ i, g (k i)) ν :=
    (Integrable.fintype_prod (μ := fun _ : Fin n => μ) (f := fun _ => g)
      (fun _ : Fin n => hg)).const_mul C
  have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  have hInt := hb'.mono' hM hb
  obtain ⟨G,hG,hbG,ht⟩ := pushing hS (hm.frequency.map_sum_ac n) hInt
  refine ⟨G,hG,hInt,?_,ht⟩
  exact (hbG.trans (integral_mono_ae hInt.norm hb' hb)).trans_eq (product_mass n g C)

set_option maxHeartbeats 500000 in
theorem push_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (hm : StripMeasure μ) {M : (Fin n → ℝ) → C(T,X)}
    (hM : AEStronglyMeasurable M (Measure.pi (fun _ : Fin n => μ)))
    (hg : Integrable g μ) {C : ℝ}
    (hb : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => μ), ‖M k‖ ≤ C * ∏ i, g (k i)) :
    ∃ G : ℝ → C(T,X), Integrable G μ ∧
      (∫ k, ‖G k‖ ∂μ) ≤ C * (∫ k, g k ∂μ)^n ∧
      ∀ t x, synth μ G x t = ∫ k, Multilinear.phase ((∑ i, k i)*x) • M k t
        ∂Measure.pi (fun _ : Fin n => μ) := by
  obtain ⟨G,hG,hInt,hbG,ht⟩ := push_major hm hM hg hb
  refine ⟨G,hG,hbG,?_⟩
  intro t x
  have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  rw [ht x,ContinuousMap.integral_apply (Push.integrable_phase hInt hS x)]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro k
  change Complex.exp (↑((∑ i, k i)*x)*Complex.I) • M k t =
    Multilinear.phase ((∑ i,k i)*x) • M k t
  rw [Multilinear.phase,mul_comm _ Complex.I]

set_option maxHeartbeats 500000 in
/-- Push an entire multilinear term as a continuous path. This does not
take a separate disintegration for each time, which could leave a
different null set of output frequencies at every time. -/
theorem push_paths [Nonempty T] (hm : StripMeasure μ) (Q : T → Family (Fin n) E 1)
    (hα : ∀ t, (Q t).α = α) (hc : ∀ t, (Q t).c = c)
    (hp : ∀ t, (Q t).q = p) (hχ : ∀ t, (Q t).χ = χ)
    (hL : Continuous fun t => (Q t).lambda)
    (hA : ∀ i k, Continuous fun t => (Q t).A i k)
    (hi : ∀ t i, IsGraph μ 1 0 (Q t).lambda ((Q t).A i))
    (hg : Integrable g μ) (hpos : ∀ k, 0 ≤ g k)
    (hslots : ∀ᵐ k ∂μ, ∀ t i, (1+(Q t).lambda*|k|) * ‖(Q t).A i k‖ ≤ g k) :
    ∃ G : ℝ → C(T,Jet E 1), Integrable G μ ∧
      (∫ k, ‖G k‖ ∂μ) ≤ SlowCoefficient.constant α c p 1 * (n:ℝ)^2 *
        8^n * (∫ k, g k ∂μ)^n ∧
      ∀ t x y, component E 1 0 (synth μ G x t) y = (Q t).form μ 0 x y := by
  let M : (Fin n → ℝ) → C(T,Jet E 1) := fun k =>
    ⟨fun t => (Q t).coefficientJet 0 k,
      SlowContinuous.continuous Q (fun _ => k) hα hχ hc hp hL continuous_const
        (fun i => hA i _)⟩
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hd (t a) (ha : (∑ j, a j) ≤ 1) : (Q t).Domain μ a :=
    vertical_domain (Q t) le_rfl (fun i => of_full (hi t i)) ha
  have hMi t x : Integrable ((Q t).coefficientJet x) ν :=
    (Q t).coefficientJet_integrable x (hd t 0 (by simp)) (fun a ha => hd t a ha.le)
  let t₀ : T := Classical.arbitrary _
  let : SecondCountableTopology (Jet E 1) :=
    (embedding (Q t₀).shape (Q t₀).small 1).secondCountableTopology
  have hM : AEStronglyMeasurable M ν := measurable_paths fun t => (hMi t 0).1
  let C := SlowCoefficient.constant α c p 1 * (n:ℝ)^2 * 8^n
  have hC := SlowCoefficient.constant_nonneg α c p 1
  have hC' : 0 ≤ C := by unfold C; positivity
  have hs (i : Fin n) := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae hslots
  have hb : ∀ᵐ k ∂ν, ‖M k‖ ≤ C * ∏ i, g (k i) := by
    filter_upwards [ae_all_iff.mpr hs] with k hk
    refine (ContinuousMap.norm_le _ (mul_nonneg hC'
      (prod_nonneg fun i _ => hpos _))).mpr fun t => ?_
    have hw := (Q t).scale
    have h := SlowCoefficient.bound_phase (Q t) k 0
    rw [hα t,hc t,hp t] at h
    refine (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤
      1 + (Q t).lambda*|∑ i, k i| from le_add_of_nonneg_right (by positivity))).trans
      (h.trans ?_)
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => hk i t i)) hC'
  obtain ⟨G,hG,hbG,he⟩ := push_continuous hm hM hg hb
  refine ⟨G,hG,hbG,?_⟩
  intro t x y
  rw [he t x]
  change component E 1 0 (∫ k, Multilinear.phase ((∑ i, k i)*x) •
    (Q t).coefficientJet 0 k ∂ν) y = _
  simp_rw [phase_jet (Q t)]
  rw [component_integral (hMi t x)]
  exact integral_congr_ae (ae_of_all _ fun k => (Q t).coefficientJet_zero x k y)

variable {X : Type*} [NormedAddCommGroup X] {F : ∀ q : ℕ, terms q X}

omit [SigmaFinite μ] in
theorem path_block_bound {C r : ℝ}
    (hF : ∀ i j, Integrable (F q i j) μ)
    (hb : ∀ i j, (∫ k, ‖F q i j k‖ ∂μ) ≤ C * ((q:ℝ)+2)^2 * 8^(q+2) * r^(q+2)) :
    (∫ k, ‖block (F q) k‖ ∂μ) ≤ C * ((q:ℝ)+2)^4 * 8^(q+2) * r^(q+2) := by
  have hi (i : Fin (q+2)) :=
    integrable_finsetSum univ fun j _ => (hF i j).norm
  have hi' (i : Fin (q+2)) := integrable_finsetSum univ fun j _ => hF i j
  have hC : 0 ≤ C * ((q:ℝ)+2)^2 * 8^(q+2) * r^(q+2) :=
    (integral_nonneg fun _ => norm_nonneg _).trans (hb 0 0)
  refine (integral_mono (integrable_finsetSum univ fun i _ => hi' i).norm
    (integrable_finsetSum univ fun i _ => hi i) (fun k => ?_)).trans ?_
  · exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [fun i => integral_finsetSum univ (fun j _ => (hF i j).norm)]
  refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => hb i j)).trans ?_
  rw [sum_const,sum_const,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add_right (one_le_two : (1:ℝ) ≤ 2) (q:ℝ)) hC) (by positivity)).trans_eq ?_
  ring

omit [SigmaFinite μ] in
theorem path_absolute {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hs : r ≤ 1/32)
    (hF : ∀ q i j, Integrable (F q i j) μ)
    (hb : ∀ q i j, (∫ k, ‖F q i j k‖ ∂μ) ≤ C * ((q:ℝ)+2)^2 * 8^(q+2) * r^(q+2)) :
    Absolute μ (joint 1 0 0) (fun q => block (F q)) := by
  have hi (q : ℕ) : Integrable (block (F q)) μ :=
    integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => hF q i j
  refine ⟨fun q => (hi q).1,?_⟩
  obtain ⟨K,hK,hk⟩ := coefficient_bound 4
  have hsmall : (16 : ℝ≥0∞) * ENNReal.ofReal r ≤ 2⁻¹ := by
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hs) _).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  let D := ENNReal.ofReal C * K * (ENNReal.ofReal r)^2
  have hd : D < ⊤ := by unfold D; finiteness
  refine lt_of_le_of_lt (b := ∑' q : ℕ, D * (2:ℝ≥0∞)⁻¹^q) (tsum_le_tsum fun q => ?_) ?_
  · simp only [joint,analytic,Wiener.horizontal,zero_mul,Real.exp_zero,
      ENNReal.ofReal_one,ENNReal.ofReal_zero,add_zero,one_pow,mul_one]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi q)]
    refine (ENNReal.ofReal_le_ofReal (path_block_bound (hF q) (hb q))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow hr,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
    rw [mul_assoc (ENNReal.ofReal C),pow_add (ENNReal.ofReal r)]
    refine (mul_le_mul_left (mul_le_mul_right (hk q) _) _).trans ?_
    rw [show ENNReal.ofReal C * (K * 16^q) *
        (ENNReal.ofReal r ^ q * ENNReal.ofReal r ^ 2) =
      D * (16^q * ENNReal.ofReal r ^ q) by unfold D; ac_rfl,← mul_pow]
    exact mul_le_mul_right (pow_le_pow_left₀ zero_le hsmall q) _
  · rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top hd (by norm_num)

open SourceMajorant

/-- The background x and the two perturbations u and v are genuine
graph inputs with continuous frequency paths. -/
structure Inputs (μ : Measure ℝ) [SigmaFinite μ] (P : T → Data E) where
  base : Data E
  hp : ∀ t, (P t).p = base.p
  hα : ∀ t, (P t).α = base.α
  hc : ∀ t, (P t).c = base.c
  hχ : ∀ t, (P t).χ = base.χ
  hL : Continuous fun t => (P t).L
  x : ∀ t, space μ (P t).L E
  u : ∀ t, space μ (P t).L E
  v : ∀ t, space μ (P t).L E
  hx : ∀ k, Continuous fun t => (x t).val k
  hu : ∀ k, Continuous fun t => (u t).val k
  hv : ∀ k, Continuous fun t => (v t).val k

variable {P : T → Data E} (d : Inputs μ P) {U : Profile} {R : T → ℝ}

omit [CompactSpace T] [T2Space T] [SecondCountableTopology T] in
theorem Inputs.rest_cont (i : Fin (q+2)) (j : Fin (q+1)) (r : Fin (q+2)) (k : ℝ) :
    Continuous fun t => (remainderInputs (d.x t) (d.u t) (d.v t) i j r).val k := by
  have hx := d.hx k
  have hu := d.hu k
  have hv := d.hv k
  simp only [remainderInputs,TameNorm.pivot,TameNorm.initial,TameNorm.step,TameNorm.cut,
    Function.comp_apply,Function.update_apply]
  split_ifs <;> try simp only [Submodule.coe_sub,Submodule.coe_add,Pi.sub_apply,Pi.add_apply]
  all_goals fun_prop

omit [CompactSpace T] [T2Space T] in
theorem Inputs.common [Nonempty T] (hr : ∀ t, 0 ≤ R t)
    (hs : bracket μ 0 U ≤ 1/32)
    (h₂ : ∀ t, Scaled μ (R t) (envelopeInput (P t) (d.x t) (d.u t) (d.v t)) 1 U) :
    ∃ g : ℝ → ℝ, Integrable g μ ∧ (∀ k, 0 ≤ g k) ∧ (∫ k, g k ∂μ) ≤ 1/32 ∧
      ∀ᵐ k ∂μ, ∀ t, envelopeInput (P t) (d.x t) (d.u t) (d.v t) k ≤ ENNReal.ofReal (g k) := by
  have hm := (h₂ (Classical.arbitrary _)).right
  rw [bracket_eq hm] at hs
  simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one] at hs
  have hf := (hs.trans_lt (by finiteness)).ne
  have ht := ae_lt_top' hm.aemeasurable hf
  refine ⟨fun k => (U k).toReal, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · rw [integral_toReal hm.aemeasurable ht]
    simpa [ENNReal.toReal_div] using ENNReal.toReal_mono (by finiteness) hs
  let W : ℝ → C(T,ℝ) := fun k =>
    ⟨fun t => (1+(P t).L*|k|) *
       (‖(d.x t).val k‖ + ‖(d.u t).val k‖ + ‖(d.v t).val k‖),
      (continuous_const.add (d.hL.mul continuous_const)).mul
        (((d.hx k).norm.add (d.hu k).norm).add (d.hv k).norm)⟩
  have he (k t) : ENNReal.ofReal (W k t) =
      envelopeInput (P t) (d.x t) (d.u t) (d.v t) k := by
    have h := (P t).scale
    simp only [W,ContinuousMap.coe_mk,envelopeInput,Pi.add_apply,density_eq h,mul_add]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hb (t : T) : ∀ᵐ k ∂μ, ENNReal.ofReal (W k t) *
      Push.radiusWeight 1 (R t) k ≤ U k := by
    filter_upwards [(h₂ t).bound] with k hk
    rw [he,Push.radiusWeight,one_mul,mul_comm]
    simpa only [Pi.mul_apply,one_smul] using! hk
  filter_upwards [Push.simultaneous_weights (fun _ => 1) R hb,ht] with k hk ht
  intro t
  rw [ENNReal.ofReal_toReal ht.ne,← he]
  refine le_trans (le_mul_of_one_le_right' ?_) (hk t)
  rw [Push.radiusWeight,one_mul,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (hr t) (abs_nonneg _)))

variable [Nonempty T]

theorem Inputs.terms (hm : StripMeasure μ)
    (hg : Integrable g μ) (hpos : ∀ k, 0 ≤ g k)
    (h : ∀ᵐ k ∂μ, ∀ t, envelopeInput (P t) (d.x t) (d.u t) (d.v t) k ≤ ENNReal.ofReal (g k))
    (q : ℕ) (i : Fin (q+2)) (j : Fin (q+1)) :
    ∃ G : ℝ → C(T,Jet E 1), Integrable G μ ∧
      (∫ k, ‖G k‖ ∂μ) ≤ SlowCoefficient.constant d.base.α d.base.c
        (fun y => (d.base.p y : ℂ)) 1 * ((q:ℝ)+2)^2 *
        8^(q+2) * (∫ k, g k ∂μ)^(q+2) ∧
      ∀ t x y, component E 1 0 (synth μ G x t) y =
        GraphLinearJet.form (P t) μ q x y (remainderInputs (d.x t) (d.u t) (d.v t) i j) := by
  let V := fun t => remainderInputs (d.x t) (d.u t) (d.v t) i j
  let Q := fun t => family (P t) (V t)
  have hs : ∀ᵐ k ∂μ, ∀ t r, (1+(Q t).lambda*|k|) * ‖(Q t).A r k‖ ≤ g k := by
    filter_upwards [h] with k hk
    intro t r
    apply (ENNReal.ofReal_le_ofReal_iff (hpos k)).mp
    change ENNReal.ofReal ((1+(P t).L*|k|) * ‖(V t r).val k‖) ≤ _
    rw [← density_eq (P t).scale]
    refine le_trans ?_ (hk t)
    have hu := changes_le (P t) (d.x t) (d.u t) (d.v t) k
    by_cases hr : r = 0
    · subst r
      unfold V
      rw [TameNorm.remainder_zero]
      exact (delta_le (P t) (d.u t) (d.v t) k).trans hu
    by_cases hr' : r = j.succ
    · subst r
      exact ((marked (P t) (d.x t) (d.u t) (d.v t) i j).2 k).trans hu
    exact rest _ _ _ _ i j r hr hr' k
  obtain ⟨G,hG,hb,hi⟩ := push_paths hm Q (p := fun y => (d.base.p y : ℂ)) d.hα d.hc
    (fun t => by change (fun y => ((P t).p y : ℂ)) = _; rw [d.hp]) d.hχ d.hL
    (d.rest_cont i j) (fun t r => space_graph (P t).scale (V t r)) hg hpos hs
  refine ⟨G,hG,by simpa using hb,fun t x y => (hi t x y).trans ?_⟩
  exact (GraphLinearJet.form_eq (P t) (V t) x y).symm

omit [SigmaFinite μ] in
theorem synth_fin [NormedSpace ℂ X] (H : Fin n → ℝ → X)
    (h : ∀ i, Integrable (H i) μ) (x : ℝ) :
    synth μ (fun k => ∑ i, H i k) x = ∑ i, synth μ (H i) x := by
  have hb := synth_lc univ (fun _ => 1) H (fun i _ => h i) x
  unfold linearCombination at hb
  simpa only [one_smul] using hb

omit [SigmaFinite μ] in
theorem synth_block [NormedSpace ℂ X] (H : terms q X)
    (hi : ∀ i j, Integrable (H i j) μ) (x : ℝ) :
    synth μ (block H) x = ∑ i, ∑ j, synth μ (H i j) x := by
  have h (i : Fin (q+2)) :
      Integrable (fun k => ∑ j, H i j k) μ :=
    integrable_finsetSum univ fun j _ => hi i j
  unfold block
  rw [synth_fin (fun i k => ∑ j, H i j k) h]
  simp_rw [fun i => synth_fin (H i) (hi i) x]

set_option maxHeartbeats 500000 in
omit [Nonempty T] [T2Space T] [SecondCountableTopology T] in
theorem Inputs.inverse {H : ∀ q : ℕ, GraphRemainder.terms q C(T,Jet E 1)}
    (hi : ∀ q i j, Integrable (H q i j) μ)
    (he : ∀ q i j t x y, component E 1 0 (synth μ (H q i j) x t) y =
      GraphLinearJet.form (P t) μ q x y (remainderInputs (d.x t) (d.u t) (d.v t) i j))
    (q : ℕ) (t : T) (x : ℝ) (y : E) :
    component E 1 0 (synth μ (block (H q)) x t) y =
      residualTerm (P t) (d.x t) (d.u t) (d.v t) q x y := by
  unfold residualTerm
  dsimp only
  rw [synth_block (H q) (hi q),
    TameNorm.difference (d.x t) (d.u t) (d.v t) _
      (fun w e => GraphLinearJet.form_symmetric (P t) w x y e)]
  simp_rw [sum_apply,map_sum,sum_apply]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => he q i j t x y))

/-- Construction of the time-path representative from the input
functions alone, with absolute convergence in the integral of the
supremum over the whole time interval. -/
theorem Inputs.exists_path (hm : StripMeasure μ) (hr : ∀ t, 0 ≤ R t)
    (hs : bracket μ 0 U ≤ 1/32)
    (h₂ : ∀ t, Scaled μ (R t) (envelopeInput (P t) (d.x t) (d.u t) (d.v t)) 1 U) :
    ∃ p : Path μ P, p.x = d.x ∧ p.u = d.u ∧ p.v = d.v ∧
      p.base = d.base ∧ Integrable p.coeff μ := by
  obtain ⟨g,hg,hpos,hsmall,h⟩ := d.common hr hs h₂
  choose H hH hb he using d.terms hm hg hpos h
  have ha := path_absolute (SlowCoefficient.constant_nonneg ..)
    (integral_nonneg hpos) hsmall hH hb
  have hi : Integrable (series H) μ := ha.integrable (one_le_joint 1 le_rfl 0)
  refine ⟨⟨d.base,d.hp,d.x,d.u,d.v,series H,
    fun t => (ContinuousMap.evalCLM ℂ t).integrable_comp hi,?_⟩,rfl,rfl,rfl,rfl,hi⟩
  intro t x y
  let V := ContinuousMap.evalCLM ℂ (M := Jet E 1) t
  have hh := (KernelSeries.synth_hasSum ha le_rfl x).map V V.continuous
  change HasSum _ (component E 1 0 (synth μ (fun k => V (series H k)) x) y)
  rw [StarProduct.synth_map V hi]
  simp_rw [← d.inverse hH he]
  exact (hh.map (component E 1 0) (component E 1 0).continuous).map
    (ContinuousMap.evalCLM ℂ y) (ContinuousMap.evalCLM ℂ y).continuous

end ContinuousPaths

section Moments
open SourceMajorant
variable {J : ℝ} {V : Profile}

def charge (V : Profile) : Profile := fun k => (1+‖k‖ₑ) * V k

omit [SigmaFinite μ] in
theorem bracket_charge (h : Measurable V) : bracket μ 0 (charge V) = moment μ V := by
  have hc : Measurable (charge V) :=
    (by fun_prop : Measurable fun k : ℝ => (1:ℝ≥0∞)+‖k‖ₑ).fun_mul h
  rw [bracket_eq hc]
  simp [moment,charge,analytic]

omit [SigmaFinite μ] in
theorem with_horizontal (f : Profile) {a : ℝ≥0∞} {L : ℝ}
    (hJ : 1 ≤ J) (hL : 0 ≤ L) (hl : L ≤ J)
    (hf : Measurable f) (hv : Measurable V)
    (h : ∀ᵐ k ∂μ, analytic ρ k * f k ≤ a * V k) :
    Scaled μ ρ (fun k => f k * (1+horizontal L k)) (a * ENNReal.ofReal J) (charge V) := by
  refine ⟨hf.fun_mul (measurable_const.add (measurable_horizontal _)),
    (by fun_prop : Measurable fun k : ℝ => (1:ℝ≥0∞)+‖k‖ₑ).fun_mul hv,?_⟩
  filter_upwards [h] with k hk
  have he : 1+horizontal L k ≤ ENNReal.ofReal J * (1+‖k‖ₑ) := by
    have hp := zero_le_one.trans hJ
    rw [← ofReal_norm,Real.norm_eq_abs,← ENNReal.ofReal_one, Wiener.horizontal,
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_mul hp]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add,mul_one]
    exact add_le_add hJ (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,charge,← mul_assoc]
  exact (mul_le_mul' hk he).trans_eq (by ac_rfl)

theorem fixed_cost {P B : Data E} (hα : P.α = B.α) (hc : P.c = B.c)
    (hp : P.p = B.p) (hε : P.ε = B.ε) :
    energyConstant P = energyConstant B ∧ kernelCost P = kernelCost B := by
  cases P
  cases B
  dsimp only at hα hc hp hε
  subst_vars
  exact ⟨rfl,rfl⟩

variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [T2Space T]
  [CompactSpace T] [Nonempty T] {P : T → Data E} (d : Inputs μ P)

set_option maxHeartbeats 500000 in
/-- Common frequency envelopes for the three ordinary input controls.
On the late interval use W = w Λ₁ and Z = w. The last control costs L⁵
because the energy discount is at least L⁻⁵, whereas the two ordinary
C¹ controls use no such discount. -/
theorem Inputs.T₃ (hm : StripMeasure μ) {R W Z : T → ℝ} {U M : Profile} {D L : ℝ}
    (hε : ∀ t, (P t).ε = d.base.ε)
    (hD : 1 ≤ D) (hl : ∀ t, 1 ≤ D * (P t).L)
    (hJ : 1 ≤ J) (hh : ∀ t, (P t).L ≤ J)
    (hr : ∀ t, 0 ≤ R t) (hw : ∀ t, 0 < W t) (hz : ∀ t, 0 < Z t)
    (hv : Measurable V) (hM : Measurable M)
    (hs : bracket μ 0 U ≤ 1/32)
    (h₂ : ∀ t, Scaled μ (R t) (envelopeInput (P t) (d.x t) (d.u t) (d.v t)) 1 U)
    (h₁ : ∀ t, ∀ᵐ k ∂μ, analytic (R t) k * (‖(d.u t).val k‖ₑ+‖(d.v t).val k‖ₑ)
      ≤ ENNReal.ofReal (W t) * V k)
    (h₃ : ∀ t, ∀ᵐ k ∂μ, analytic (R t) k * tau (P t) (d.u t-d.v t).val k
      ≤ ENNReal.ofReal (Z t) * ENNReal.ofReal (L^5) * M k)
    (h₄ : ∀ t, ∀ᵐ k ∂μ, analytic (R t) k * ‖(d.u t-d.v t).val k‖ₑ
      ≤ ENNReal.ofReal (W t) * M k) :
    ∃ p : Path μ P, p.x = d.x ∧ p.u = d.u ∧ p.v = d.v ∧
      p.base = d.base ∧ Integrable p.coeff μ ∧
      moment μ (weightedSup (fun t => W t * Z t) R p.energyPath) ≤ ENNReal.ofReal D *
        (2 * energyConstant d.base * polynomial 3 * ENNReal.ofReal J ^ 2 *
          ENNReal.ofReal (L^5)) * (2 * moment μ V * moment μ M) ∧
      moment μ (weightedSup (fun t => W t ^ 2) R p.jetPath) ≤ ENNReal.ofReal D *
        (kernelCost d.base * polynomial 4 * ENNReal.ofReal J ^ 2) *
        (2 * moment μ V * moment μ M) := by
  obtain ⟨p,hx,hu,hv',he,hi⟩ := d.exists_path hm hr hs h₂
  refine ⟨p,hx,hu,hv',he,hi,?_⟩
  have hc (t) := fixed_cost (d.hα t) (d.hc t) (d.hp t) (hε t)
  have hV (t) : Scaled μ (R t) (changes (P t) (d.u t) (d.v t))
      (ENNReal.ofReal (W t) * ENNReal.ofReal J) (charge V) := by
    have h := with_horizontal (fun k => ‖(d.u t).val k‖ₑ + ‖(d.v t).val k‖ₑ)
      hJ (P t).scale (hh t) (((d.u t).property.1.measurable.eNorm).add
        (d.v t).property.1.measurable.eNorm) hv (h₁ t)
    simpa only [add_mul,changes,Pi.add_def,density] using! h
  have hH (t) := with_horizontal (tau (P t) (d.u t-d.v t).val)
    hJ (P t).scale (hh t) (measurable_tau _ _ (d.u t-d.v t).property.1) hM (h₃ t)
  have hQ (t) := with_horizontal (fun k => ‖(d.u t-d.v t).val k‖ₑ)
    hJ (P t).scale (hh t) (d.u t-d.v t).property.1.measurable.eNorm hM (h₄ t)
  rw [← bracket_charge hv,← bracket_charge hM]
  refine p.T₃ (Y := fun t => ENNReal.ofReal (W t) * ENNReal.ofReal J)
    (Z := fun t => ENNReal.ofReal (Z t) * ENNReal.ofReal (L^5) * ENNReal.ofReal J)
    hm hD hl hr (fun t => pow_pos (hw t) 2) (fun t => mul_pos (hw t) (hz t)) ?_ ?_ hs ?_ ?_ ?_ ?_
  · intro t
    rw [(hc t).1, ENNReal.ofReal_mul (hw t).le, pow_two]
    exact le_of_eq (by ac_rfl)
  · intro t
    rw [(hc t).2, ENNReal.ofReal_pow (hw t).le,pow_two,pow_two]
    exact le_of_eq (by ac_rfl)
  · rw [hu,hv']
    exact hV
  · rw [hx,hu,hv']
    exact h₂
  · rw [hu,hv']
    exact hH
  · rw [hu,hv']
    exact hQ

end Moments

section Controls
open SourceMajorant

/-- A single frequency slot estimate, with the central band
discount retained. Frequencies of either sign and zero are allowed. -/
theorem slots {P : Data E} {z : ℝ → Jet E 1} {k ρ L δ W W₀ Z : ℝ}
    {v f₀ f₁ : ℝ≥0∞} (hl : 0 ≤ L) (hd : 1 ≤ L^5 * δ) (hw : W₀ ≤ W)
    (hv : analytic ρ k * tau P z k ≤ ENNReal.ofReal Z * v)
    (h₀ : analytic ρ k * ‖component E 1 0 (z k)‖ₑ ≤ ENNReal.ofReal W₀ * f₀)
    (h₁ : analytic ρ k * ‖component E 1 1 (z k)‖ₑ ≤ ENNReal.ofReal W * f₁) :
    let S := ENNReal.ofReal δ * v + f₀ + f₁
    analytic ρ k * tau P z k ≤ ENNReal.ofReal Z * ENNReal.ofReal (L^5) * S ∧
    analytic ρ k * ‖z k‖ₑ ≤ ENNReal.ofReal W * S := by
  intro S
  have hδ : 1 ≤ ENNReal.ofReal (L^5) * ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hd
  constructor
  · refine hv.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right
    refine (le_mul_of_one_le_left' hδ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (show ENNReal.ofReal δ * v ≤ S from le_self_add.trans le_self_add) _
  · have he : ‖z k‖ₑ = ‖component E 1 0 (z k)‖ₑ + ‖component E 1 1 (z k)‖ₑ := by
      rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,norm_eq_sum,Fin.sum_univ_two,
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      rfl
    rw [he,mul_add]
    refine (add_le_add (h₀.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _)) h₁).trans ?_
    rw [← mul_add]
    exact mul_le_mul_right (show f₀+f₁ ≤ S from add_le_add le_add_self le_rfl) _

variable {T : Type*} [TopologicalSpace T] {W R : T → ℝ}
    {A B : Profile}

omit [SigmaFinite μ] [TopologicalSpace T] in
/-- The small common denominator for the envelope series follows by
charging the two perturbations once. This uses exactly one horizontal
moment of the input majorant. -/
theorem common_envelope (x y : T → Profile) {a : ℝ≥0∞}
    (hx : ∀ t, Scaled μ (R t) (x t) 1 A)
    (hy : ∀ t, Scaled μ (R t) (y t) (ENNReal.ofReal (W t)) (charge B))
    (ha : ∀ t, ENNReal.ofReal (W t) ≤ a)
    (hA : Measurable A) (hB : Measurable B)
    (hs : bracket μ 0 A + a * moment μ B ≤ 1/32) :
    ∃ U : Profile, bracket μ 0 U ≤ 1/32 ∧
      ∀ t, Scaled μ (R t) (x t + y t) 1 U := by
  have hc : Measurable (charge B) :=
    (by fun_prop : Measurable fun k : ℝ => (1:ℝ≥0∞)+‖k‖ₑ).fun_mul hB
  let G : Profile := fun k => a * charge B k
  have hG : Measurable G := measurable_const.fun_mul hc
  refine ⟨A+G,?_,?_⟩
  · rw [TameNorm.bracket_add hA.aemeasurable hG.aemeasurable]
    unfold G
    rw [bracket_smul hc,bracket_charge hB]
    exact hs
  intro t
  refine ⟨(hx t).left.add (hy t).left,hA.add hG,?_⟩
  filter_upwards [(hx t).bound,(hy t).bound] with k hk hj
  simp only [Pi.mul_apply,Pi.add_apply,one_mul,Pi.smul_apply,smul_eq_mul,mul_add] at hk hj ⊢
  exact add_le_add hk (hj.trans (mul_le_mul_left (ha t) _))

omit [SigmaFinite μ] in
/-- Enlarge the output normalizing weight at the cost of a constant.
This is the passage from the displayed T₃ estimates to the weights
in (st:w1), including the early interval. -/
theorem change_weight {Z : T → ℝ} {c : ℝ}
    (F : ℝ → C(T,ℝ)) (hw : ∀ t, 0 < W t) (hz : ∀ t, 0 < Z t)
    (hc : 0 ≤ c) (h : ∀ t, W t ≤ c * Z t) :
    moment μ (weightedSup Z R F) ≤ ENNReal.ofReal c * moment μ (weightedSup W R F) := by
  rw [moment,moment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun k => ?_
  rw [mul_left_comm (ENNReal.ofReal c)]
  apply mul_le_mul_right
  simp only [weightedSup,ENNReal.mul_iSup]
  apply iSup_mono
  intro t
  rw [mul_left_comm (ENNReal.ofReal c)]
  apply mul_le_mul_right
  rw [Push.radiusWeight,Push.radiusWeight,← ENNReal.ofReal_mul hc,← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have ht := h t
  have h₁ := hw t
  have h₂ := hz t
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ h₂ h₁,one_mul]
  exact ht

end Controls

end Gsqg.SourceQuadratic
