module

public import Gsqg.GraphCoupling

@[expose] public section

/-!
# The linear coupling, §3, Proposition 3.10(a)

The direction is placed in slot 0. A C⁰ direction is sufficient for
the series itself. The free slots are always 0 and 1 here. All other
slots are copies of the same background with their full ℓ₁ weights.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphLinear
open GraphFrequency GraphSlots GraphCoupling KernelFrequency KernelFubini ModeContinuity
open StarProduct VerticalJet AnalyticGraph Wiener
open Gsqg.Multilinear (majorant strip frequencies spectral)

variable {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} {r q : ℕ}

/-- Parameters common to the finite and infinite cutoff and all n. -/
structure Data (E : Set ℝ) where
  α : ℝ
  c : ℝ
  ε : ℝ
  L : ℝ
  χ : ℝ → ℝ
  p : ℝ → ℝ
  small : 0 < α
  upper : α < 1
  positive : 0 ≤ c
  scale : 0 ≤ L
  cutoff : Measurable χ
  bounded : ∀ t, |χ t| ≤ 1
  signed : KernelProfile.Signed ε p
  shape : E = ModeLeibniz.profile ε

/-- One slot of arbitrary vertical order r, then q+1 first-order
background slots. -/
def orders (r q : ℕ) : Fin (q+2) → ℕ := Fin.cons r (fun _ => 1)

def slots (Z : ℝ → Jet E 1) (z : ℝ → Jet E r) (q : ℕ) :
    ∀ i, ℝ → Jet E (orders r q i) :=
  Fin.cons (α := fun i => ℝ → Jet E (orders r q i)) z (fun _ => Z)

variable (P : Data E) (Z : ℝ → Jet E 1) (z : ℝ → Jet E r)

omit [CompactSpace E] in
theorem slots_measurable (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z)
    (q : ℕ) (i : Fin (q+2)) : StronglyMeasurable (slots Z z q i) := by
  cases i using Fin.cases with
  | zero => exact hz
  | succ j => exact hZ

def sigma (z : ℝ → Jet E r) (k : ℝ) := ‖component E r 0 (z k)‖ₑ

def ell (k : ℝ) := ENNReal.ofReal ((1+P.L*|k|) * ‖Z k‖)

def phi (y : ℝ) := Real.sqrt |P.p y|

def tau (k : ℝ) := ENNReal.ofReal (weighted (phi P) (component E r 0 (z k)))

theorem measurable_sigma (hz : StronglyMeasurable z) : Measurable (sigma z) :=
  ((component E r 0).continuous.comp_stronglyMeasurable hz).measurable.eNorm

theorem measurable_ell (hZ : StronglyMeasurable Z) : Measurable (ell P Z) := by
  unfold ell
  exact (Measurable.mul (by fun_prop) hZ.norm.measurable).ennreal_ofReal

theorem measurable_tau (hz : StronglyMeasurable z) : Measurable (tau P z) := by
  obtain ⟨s,hs,he⟩ := energy_seminorm (P.signed.profile_weight P.shape (Nat.zero_le 1))
  unfold tau phi
  simp_rw [← he]
  exact (hs.comp_stronglyMeasurable ((component E r 0).continuous.comp_stronglyMeasurable
    hz)).measurable.ennreal_ofReal

theorem pair_bounds (hZ : StronglyMeasurable Z) (q : ℕ) :
    PairBounds (slots Z z q) 0 (remaining 1) 1 P.L (sigma Z) (ell P Z) := by
  apply of_slots (by simp) (measurable_sigma Z hZ) (measurable_ell P Z hZ)
  · intro t
    exact le_rfl
  intro j hj _ t
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ j =>
    change ENNReal.ofReal ((1+P.L*|t|) *
      (‖component E 1 0 (Z t)‖ + ‖component E 1 1 (Z t)‖)) ≤ ell P Z t
    rw [ell_one]
    exact le_rfl

/-- The form at exponent n=q+2 as an absolute inverse frequency integral. -/
def form (μ : Measure ℝ) [SigmaFinite μ] (q : ℕ) (x : ℝ) (y : E) : ℂ :=
  ∫ k, spectral (CauchyKernel.coefficient (Fintype.card (Fin (q+2))-1) P.α P.c P.χ
      (KernelProfile.Signed.multiplier P.p 0) y) P.L y (scalar (slots Z z q) 0) x k
    ∂frequencies (Fin (q+2)) μ

def supConstant :=
  ENNReal.ofReal (P.c * P.signed.supNorm E 0 * ∫ t, majorant P.α t ∂strip)

def energyConstant :=
  ENNReal.ofReal (P.c * P.signed.constant * P.signed.rootNorm E * ∫ t, majorant P.α t ∂strip)

variable [SigmaFinite μ] {ρ : ℝ}

abbrev Bound (μ : Measure ℝ) (q : ℕ) (G : ℝ → C(E,ℂ)) :=
  Estimates (slots Z z q) 0 μ (remaining 1) P.L P.α P.c (P.signed.supNorm E 0) P.χ
    (KernelProfile.Signed.multiplier P.p 0) G

theorem single (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hZ : StronglyMeasurable Z)
    (hz : StronglyMeasurable z) (hb : IsGraph μ 1 ρ P.L Z) (hi : Integrable z μ)
    (q : ℕ) : ∃ G, Bound P Z z μ q G := by
  have hd : ∀ i ∈ remaining (1 : Fin (q+2)), (0:ℕ) < orders r q i := by
    intro i h
    cases i using Fin.cases with
    | zero => exact ((remaining_iff.mp h).2 rfl).elim
    | succ j => exact Nat.zero_lt_one
  have hc := (ModeContinuity.two_free (show (0 : Fin (q+2)) ≠ 1 by simp)).2.2
  have hf : ∀ i ∉ remaining (1 : Fin (q+2)),
      Integrable (fun k => ‖component E (orders r q i) 0 (slots Z z q i k)‖) μ := by
    intro i _
    cases i using Fin.cases with
    | zero => exact ((component E r 0).integrable_comp hi).norm
    | succ j => exact ((component E 1 0).integrable_comp (hb.integrable hρ)).norm
  have hw : ∀ i ∈ remaining (1 : Fin (q+2)), Integrable (fun k => (1+P.L*|k|) *
      (‖component E (orders r q i) 0 (slots Z z q i k)‖ +
        ‖component E (orders r q i) 1 (slots Z z q i k)‖)) μ := by
    intro i h
    cases i using Fin.cases with
    | zero => exact ((remaining_iff.mp h).2 rfl).elim
    | succ j => exact GraphInputs.weighted_component hb hρ P.scale 0
  obtain ⟨G,hG,_⟩ := P.signed.frequencies (slots Z z q) 0 P.shape hd P.scale hm.frequency
    hc (slots_measurable Z z hZ hz q) hf hw P.small P.upper P.positive P.cutoff P.bounded
    (Nat.zero_le 1)
  exact ⟨G,hG⟩

theorem single_sup (hm : StripMeasure μ) (hZ : StronglyMeasurable Z)
    (hz : StronglyMeasurable z) {G : ℝ → C(E,ℂ)} (h : Bound P Z z μ q G) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ ≤ supConstant P * 8^(q+2) *
      sandwich μ (sigma Z) (starPow μ (ell P Z) q) (sigma z) k := by
  apply pair_sup hm h (pair_bounds P Z z hZ q) (measurable_sigma z hz)
  intro t
  rw [ofReal_norm]
  exact le_rfl

theorem single_energy (hm : StripMeasure μ) (hZ : StronglyMeasurable Z)
    (hz : StronglyMeasurable z) {G : ℝ → C(E,ℂ)} (h : Bound P Z z μ q G) :
    ∀ᵐ k ∂μ, ENNReal.ofReal (weighted (phi P) (G k)) ≤ energyConstant P * 8^(q+2) *
      sandwich μ (sigma Z) (starPow μ (ell P Z) q) (tau P z) k :=
  pair_energy hm h (pair_bounds P Z z hZ q) (P.signed.profile_weight P.shape (Nat.zero_le 1))
    (measurable_tau P z hz) (fun _ => le_rfl)

omit [SigmaFinite μ] in
/-- The genuinely small input in the convolution powers is ℓ₁. -/
theorem ell_bracket (hZ : StronglyMeasurable Z) :
    bracket μ ρ (ell P Z) = AnalyticGraph.mass μ 1 ρ P.L Z := by
  rw [mass_bracket hZ.aestronglyMeasurable]
  congr 1
  funext t
  have hp := P.scale
  rw [ell,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_one,ofReal_norm,pow_one,mul_comm]
  rfl

omit [SigmaFinite μ] in
theorem sigma_bracket (hz : StronglyMeasurable z) :
    bracket μ ρ (sigma z) =
      AnalyticGraph.mass μ 0 ρ P.L (fun k => component E r 0 (z k)) := by
  rw [mass_bracket ((component E r 0).continuous.comp_stronglyMeasurable hz).aestronglyMeasurable]
  simp only [pow_zero,mul_one]
  rfl

omit [SigmaFinite μ] in
theorem sigma_finite (hz : StronglyMeasurable z) (hi : Integrable z μ) :
    bracket μ 0 (sigma z) < ⊤ := by
  rw [bracket_eq (measurable_sigma z hz)]
  simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  exact hasFiniteIntegral_iff_eNorm.mp ((component E r 0).integrable_comp hi).2

theorem background (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hZ : StronglyMeasurable Z)
    (hsmall : AnalyticGraph.mass μ 1 ρ P.L Z ≤ 1/32) :
    bracket μ ρ (star μ (sigma Z) (envelope μ (ell P Z))) ≤
      2 * AnalyticGraph.mass μ 0 ρ P.L (fun k => component E 1 0 (Z k)) ∧
    bracket μ ρ (star μ (fun k => ‖Z k‖ₑ) (envelope μ (ell P Z))) ≤
      2 * AnalyticGraph.mass μ 0 ρ P.L Z := by
  rw [← ell_bracket P Z hZ] at hsmall
  constructor
  · rw [← sigma_bracket P Z hZ]
    exact bracket_background (conv hm) (zero hm) hρ hsmall _
  · rw [mass_bracket hZ.aestronglyMeasurable]
    simp only [pow_zero,mul_one]
    exact bracket_background (conv hm) (zero hm) hρ hsmall _

/-- Multiplicity n, with q=n−2. -/
def linear (G : ℕ → ℝ → C(E,ℂ)) (q : ℕ) (k : ℝ) := ((q:ℝ)+2) • G q k

def energy : C(E,ℂ) →L[ℝ] Lp ℂ 2 (volume.restrict E) :=
  (energyMap (P.signed.profile_weight P.shape (Nat.zero_le 1))).mkContinuous
    (Real.sqrt (volume.real E) * P.signed.rootNorm E)
    (fun u => (norm_energyMap _ u).le.trans
      (energy_bound (P.signed.profile_weight P.shape (Nat.zero_le 1)) u))

theorem energy_eNorm (u : C(E,ℂ)) :
    ‖energy P u‖ₑ = ENNReal.ofReal (weighted (phi P) u) := by
  rw [← ofReal_norm]
  exact congrArg _ (norm_energyMap (P.signed.profile_weight P.shape (Nat.zero_le 1)) u)

variable {G : ℕ → ℝ → C(E,ℂ)}

theorem multiplicity {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {K a : ℝ≥0∞} (h : ‖x‖ₑ ≤ K * 8^(q+2) * a) :
    ‖((q:ℝ)+2) • x‖ₑ ≤ K * (((q:ℝ≥0∞)+2) * 8^(q+2) * a) := by
  rw [eNorm_smul, ← ofReal_norm ((q:ℝ)+2),Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]
  exact (mul_le_mul_right h _).trans_eq (by ac_rfl)

theorem linear_sup (hm : StripMeasure μ) (hZ : StronglyMeasurable Z)
    (hz : StronglyMeasurable z) (h : ∀ q, Bound P Z z μ q (G q)) (q : ℕ) :
    ∀ᵐ k ∂μ, ‖linear G q k‖ₑ ≤ supConstant P * (((q:ℝ≥0∞)+2) * 8^(q+2) *
      sandwich μ (sigma Z) (starPow μ (ell P Z) q) (sigma z) k) :=
  (single_sup P Z z hm hZ hz (h q)).mono fun _ hk => multiplicity hk

theorem linear_energy (hm : StripMeasure μ) (hZ : StronglyMeasurable Z)
    (hz : StronglyMeasurable z) (h : ∀ q, Bound P Z z μ q (G q)) (q : ℕ) :
    ∀ᵐ k ∂μ, ‖energy P (linear G q k)‖ₑ ≤ energyConstant P * (((q:ℝ≥0∞)+2) * 8^(q+2) *
      sandwich μ (sigma Z) (starPow μ (ell P Z) q) (tau P z) k) := by
  filter_upwards [single_energy P Z z hm hZ hz (h q)] with k hk
  rw [linear,map_smul]
  apply multiplicity
  rwa [energy_eNorm]

theorem absolute (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z)
    (hsmall : AnalyticGraph.mass μ 1 ρ P.L Z ≤ 1/32) (hi : Integrable z μ)
    (h : ∀ q, Bound P Z z μ q (G q)) :
    Absolute μ (analytic 0) (linear G) := by
  have h₀ : IsGraph μ 1 ρ P.L Z :=
    ⟨hZ.aestronglyMeasurable, hsmall.trans_lt (by norm_num)⟩
  have hg : bracket μ 0 (ell P Z) ≤ 1/32 := by
    rw [ell_bracket P Z hZ]
    exact (mass_mono le_rfl hρ _ _ _).trans hsmall
  have hF (q : ℕ) : AEStronglyMeasurable (linear G q) μ :=
    ((h q).integrable.smul ((q:ℝ)+2)).aestronglyMeasurable
  exact (coupling_absolute (conv hm) (zero hm) le_rfl hg
    (sigma_finite Z hZ (h₀.integrable hρ)) (sigma_finite z hz hi)
    1 (K := supConstant P) ENNReal.ofReal_lt_top hF
    (by simpa only [ENNReal.rpow_one] using linear_sup P Z z hm hZ hz h)).1


/-- Absolute coefficient majorant for the first power of n. This constant
is chosen before the inputs, scale, cutoff, and analytic radius. -/
def factor := (coefficient_bound 1).choose

theorem factor_lt : factor < ⊤ := (coefficient_bound 1).choose_spec.1

theorem factor_le (q : ℕ) :
    ((q : ℝ≥0∞)+2)*8^(q+2) ≤ factor * 16^q := by
  simpa only [factor,pow_one] using (coefficient_bound 1).choose_spec.2 q

section Sum

variable {X : Type*} [NormedAddCommGroup X]
    {F : ℕ → ℝ → X} {K : ℝ≥0∞} {B g u : ℝ → ℝ≥0∞}

/-- Full series, quadratic head, and remainder after removing the
quadratic head. -/
structure Bounds (μ : Measure ℝ) (B g u : ℝ → ℝ≥0∞) (K : ℝ≥0∞) (F : ℕ → ℝ → X) : Prop where
  all : ∀ᵐ k ∂μ, ‖∑' q, F q k‖ₑ ≤ K * factor * sandwich μ B (envelope μ g) u k
  head : ∀ᵐ k ∂μ, ‖F 0 k‖ₑ ≤ K * (2 * 8^2) * star μ B u k
  tail : ∀ᵐ k ∂μ, ‖(∑' q, F q k) - F 0 k‖ₑ ≤
    K * factor * 16 * sandwich μ (star μ B g) (envelope μ g) u k

theorem sum_bounds (hm : StripMeasure μ)
    (hs : ∀ᵐ k ∂μ, Summable (fun q => F q k))
    (h : ∀ q : ℕ, ∀ᵐ k ∂μ, ‖F q k‖ₑ ≤ K * (((q:ℝ≥0∞)+2) * 8^(q+2) *
      sandwich μ B (starPow μ g q) u k)) : Bounds μ B g u K F := by
  constructor
  · filter_upwards [ae_all_iff.mpr h,sandwich_series (conv hm) B u (measurable_starPow μ g)
      (fun q => 16^q)] with k hk he
    refine le_trans eNorm_tsum_le_tsum_eNorm ?_
    change _ ≤ K * factor * sandwich μ B (fun y => ∑' q : ℕ, 16^q * starPow μ g q y) u k
    rw [← he,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun q => (hk q).trans ?_
    refine (mul_le_mul_right (mul_le_mul_left (factor_le q) _) K).trans ?_
    exact le_of_eq (by ac_rfl)
  · filter_upwards [h 0,coupling_head (conv hm) (zero hm) B g u] with k hk he
    simpa only [he,Nat.cast_zero,zero_add,mul_assoc] using hk
  · filter_upwards [hs,ae_all_iff.mpr h,ae_all_iff.mpr (coupling_extract (conv hm) B g u),
      sandwich_series (conv hm) (star μ B g) u (measurable_starPow μ g) (fun q => 16^q)]
      with k hk hF he hs'
    rw [hk.tsum_eq_zero_add,add_sub_cancel_left]
    refine le_trans eNorm_tsum_le_tsum_eNorm ?_
    change _ ≤ K * factor * 16 * sandwich μ (star μ B g)
      (fun y => ∑' q : ℕ, 16^q * starPow μ g q y) u k
    rw [← hs',← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun q => (hF (q+1)).trans ?_
    rw [he q]
    refine (mul_le_mul_right (mul_le_mul_left (factor_le (q+1)) _) K).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ac_rfl)

end Sum

/-- Proposition 3.10(a) including the head at n=2, the tail at n≥3,
and convergence of the synthesis. The use of r=0 allows a direction
with no horizontal moment and no vertical derivative. -/
theorem coupling (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z)
    (hsmall : AnalyticGraph.mass μ 1 ρ P.L Z ≤ 1/32) (hi : Integrable z μ) :
    ∃ G : ℕ → ℝ → C(E,ℂ), (∀ q, Bound P Z z μ q (G q)) ∧
      Absolute μ (analytic 0) (linear G) ∧
      (∀ x (y : E), synth μ (fun k => ∑' q, linear G q k) x y =
        ∑' q : ℕ, ((q:ℝ)+2) • form P Z z μ q x y) ∧
      Bounds μ (sigma Z) (ell P Z) (sigma z) (supConstant P) (linear G) ∧
      Bounds μ (sigma Z) (ell P Z) (tau P z) (energyConstant P)
        (fun q k => energy P (linear G q k)) := by
  have h₀ : IsGraph μ 1 ρ P.L Z :=
    ⟨hZ.aestronglyMeasurable,hsmall.trans_lt (by norm_num)⟩
  choose G hG using single P Z z hm hρ hZ hz h₀ hi
  have hab := absolute P Z z hm hρ hZ hz hsmall hi hG
  have hge := analytic_ge_one (le_refl (0:ℝ))
  have hs := (hab.ae_summable hge).mono (fun _ h => h.of_norm)
  refine ⟨G,hG,hab,?_,sum_bounds hm hs (linear_sup P Z z hm hZ hz hG),?_⟩
  · intro x y
    rw [hab.synthesis hge]
    have he (q : ℕ) : synth μ (linear G q) x y = ((q:ℝ)+2) • form P Z z μ q x y := by
      rw [synth_phase]
      simp_rw [linear,smul_comm _ ((q:ℝ)+2)]
      rw [integral_smul,smul_apply,(hG q).inverse]
      rfl
    have hu : Summable (fun q => synth μ (linear G q) x) := by
      apply Summable.of_norm
      apply tsum_eNorm_ne_top_iff_summable_norm.mp
      refine ((tsum_le_tsum ?_).trans_lt (hab.unweighted hge)).ne
      intro q
      unfold synth
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine lintegral_mono (fun k => le_of_eq ?_)
      rw [eNorm_eq_iff_norm_eq,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact ((ContinuousMap.evalCLM ℂ y).map_tsum hu).trans (tsum_congr he)
  · apply sum_bounds hm _ (linear_energy P Z z hm hZ hz hG)
    filter_upwards [hs] with k hk
    exact hk.mapL (energy P)

omit [SigmaFinite μ] in
/-- The first term sends an input frequency to its translate by the
support of the background. In particular, this is pointwise at atoms. -/
theorem head_carrier (h : Bound P Z z μ 0 (G 0)) (k : ℝ) (hk : linear G 0 k ≠ 0) :
    ∃ a b : ℝ, component E r 0 (z a) ≠ 0 ∧ component E 1 0 (Z b) ≠ 0 ∧ k = a+b := by
  have hn : k ∈ Function.support (G 0) := by
    intro he
    exact hk (by simp [linear,he])
  obtain ⟨v,hv,he⟩ := h.carrier hn
  refine ⟨v 0,v 1,hv 0,hv 1,?_⟩
  exact he.symm.trans (Fin.sum_univ_two _)

omit [SigmaFinite μ] in
/-- The energy estimate is for τ of the actual sum and its tail. -/
theorem energy_bounds (hab : Absolute μ (analytic 0) (linear G))
    (h : Bounds μ (sigma Z) (ell P Z) (tau P z) (energyConstant P)
        (fun q k => energy P (linear G q k))) :
    ∀ᵐ k ∂μ,
      ENNReal.ofReal (weighted (phi P) (∑' q, linear G q k)) ≤
        energyConstant P * factor * sandwich μ (sigma Z) (envelope μ (ell P Z)) (tau P z) k ∧
      ENNReal.ofReal (weighted (phi P) (linear G 0 k)) ≤
        energyConstant P * (2 * 8^2) * star μ (sigma Z) (tau P z) k ∧
      ENNReal.ofReal (weighted (phi P) ((∑' q, linear G q k) - linear G 0 k)) ≤
        energyConstant P * factor * 16 *
          sandwich μ (star μ (sigma Z) (ell P Z)) (envelope μ (ell P Z)) (tau P z) k := by
  filter_upwards [hab.ae_summable (analytic_ge_one (le_refl 0)),h.all,h.head,h.tail]
    with k hk hall hhead htail
  rw [← energy_eNorm,← energy_eNorm,← energy_eNorm, map_sub,(energy P).map_tsum hk.of_norm]
  exact ⟨hall,hhead,htail⟩

theorem finite_constants :
    supConstant P * factor * 16 < ⊤ ∧ energyConstant P * factor * 16 < ⊤ := by
  constructor <;> exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top factor_lt) (by simp)

end Gsqg.GraphLinear
