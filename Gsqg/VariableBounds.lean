module

public import Gsqg.Multilinear
public import Gsqg.Push
public import Gsqg.TimeWeight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Time-dependent convolution majorants (Remark 3.2, nl:param)

A Radon–Nikodym derivative chosen separately at each time need not agree with
a continuous path outside a single null set. Push the product of the scalar
majorants as another path-valued input. Its image is a representative of the
scalar convolution at each time. The inequality between the two continuous
paths then needs only a countable set of tests, even on an unbounded interval.
-/

noncomputable section
open MeasureTheory Set Filter Gsqg.Push
open scoped ENNReal

namespace Gsqg.VariableBounds

variable {n : ℕ} {T E : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {m : Measure ℝ} [SigmaFinite m]

local instance compactPiece (K : CompactExhaustion T) (j : ℕ) : CompactSpace (K j) :=
  isCompact_iff_compactSpace.mp (K.isCompact j)

local notation "μₙ" => Measure.pi (fun _ : Fin n => m)

/-- All sectionwise identities use the same output path G. No exceptional sets
are intersected over the uncountable family of times in this definition. -/
structure PathOutput (m : Measure ℝ) (M : (Fin n → ℝ) → C(T, E))
    (G : ℝ → C(T, E)) : Prop where
  input : ∀ t, Integrable (fun k => M k t) (Measure.pi (fun _ : Fin n => m))
  output : ∀ t, Integrable (fun k => G k t) m
  tests : ∀ t, ∀ φ : ℝ → ℂ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
    (∫ k, φ (∑ i, k i) • M k t ∂Measure.pi (fun _ : Fin n => m)) =
    ∫ x, φ x • G x t ∂m
  bounds : ∀ t, ∀ p : Seminorm ℝ E, Continuous p → ∀ h : Fin n → ℝ → ℝ≥0∞,
    (∀ᵐ k ∂Measure.pi (fun _ : Fin n => m), ENNReal.ofReal (p (M k t)) ≤ ∏ i, h i (k i)) →
    (fun x => ENNReal.ofReal (p (G x t))) ≤ᵐ[m] star m h

/-- Sectionwise testing and estimates after gluing along a compact exhaustion.
The input control g only ensures absolute integrability. The sharper h in
`PathOutput.bounds` can be selected after fixing t. -/
theorem path_push (hm : FrequencyMeasure m) (K : CompactExhaustion T)
    {M : (Fin n → ℝ) → C(T, E)} {g : Fin n → ℝ → ℝ}
    (hM : ∀ j, AEStronglyMeasurable (fun k => (M k).restrict (K j)) μₙ)
    (hg : ∀ i, Integrable (g i) m)
    (hbound : ∀ j, ∀ᵐ k ∂μₙ, ‖(M k).restrict (K j)‖ ≤ ∏ i, g i (k i)) :
    ∃ G : ℝ → C(T, E), PathOutput m M G ∧
      ∀ j, Integrable (fun k => (G k).restrict (K j)) m := by
  choose G hi ht hb using fun j => hm.pushforward_tests (hM j) hg (hbound j)
  have hin : ∀ j, Integrable (fun k => (M k).restrict (K j)) μₙ :=
    fun j => (Integrable.fin_nat_prod hg).mono' (hM j) (hbound j)
  obtain ⟨H, he⟩ := glue K M G hin hi (fun j => represents_of_tests (ht j))
  have hout : ∀ j, Integrable (fun k => (H k).restrict (K j)) m := by
    intro j
    refine (hi j).congr ?_
    filter_upwards [he] with k hk using (hk j).symm
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, hout⟩
  · intro t
    obtain ⟨j, hj⟩ := K.exists_mem t
    exact (ContinuousMap.evalCLM ℂ (M := E) (⟨t, hj⟩ : K j)).integrable_comp (hin j)
  · intro t
    obtain ⟨j, hj⟩ := K.exists_mem t
    exact (ContinuousMap.evalCLM ℂ (M := E) (⟨t, hj⟩ : K j)).integrable_comp (hout j)
  · intro t φ hφ hφb
    obtain ⟨j, hj⟩ := K.exists_mem t
    let s : K j := ⟨t, hj⟩
    have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
    have hin' : Integrable (fun k => φ (∑ i, k i) • (M k).restrict (K j)) μₙ :=
      (hin j).bdd_smul (φ := fun k : Fin n → ℝ => φ (∑ i, k i)) 1
      (hφ.comp hS).aestronglyMeasurable (ae_of_all _ fun k => hφb _)
    have hout' : Integrable (fun k => φ k • G j k) m := (hi j).bdd_smul (φ := φ) 1 hφ.aestronglyMeasurable
      (ae_of_all _ fun k => hφb k)
    have ht' := congrArg (fun f : C(K j, E) => f s) (ht j φ hφ hφb)
    rw [ContinuousMap.integral_apply hin' s, ContinuousMap.integral_apply hout' s] at ht'
    refine ht'.trans (integral_congr_ae ?_)
    filter_upwards [he] with k hk
    rw [← hk j]
    rfl
  · intro t p hp h hh
    obtain ⟨j, hj⟩ := K.exists_mem t
    let L := ContinuousMap.evalCLM ℝ (M := E) (⟨t, hj⟩ : K j)
    have h' := hb j (p.comp L.toLinearMap) (hp.comp L.continuous) h hh
    filter_upwards [h', he] with k hk he'
    rw [← he' j] at hk
    exact hk

variable [SecondCountableTopology T]

omit [SigmaFinite m] in
/-- Both sides depend continuously on the parameter. A countable intersection
is sufficient even if no upper bound independent of time was used. -/
theorem simultaneous {L R : ℝ → C(T, ℝ)}
    (hb : ∀ t, ∀ᵐ x ∂m, L x t ≤ R x t) :
    ∀ᵐ x ∂m, ∀ t, L x t ≤ R x t := by
  rcases isEmpty_or_nonempty T with he | he
  · exact ae_of_all _ fun _ t => isEmptyElim t
  have h := ae_all_iff.mpr fun i : ℕ => hb (TopologicalSpace.denseSeq T i)
  filter_upwards [h] with x hx
  have hc : IsClosed {t | L x t ≤ R x t} :=
    isClosed_le (L x).continuous (R x).continuous
  intro t
  exact closure_minimal (range_subset_iff.mpr hx) hc (TopologicalSpace.denseRange_denseSeq T t)

/-- The product of the time-dependent factors, as a complex-valued path. -/
def productPath (h : Fin n → ℝ → C(T, ℝ)) (k : Fin n → ℝ) : C(T, ℂ) :=
  ⟨fun t => ↑(∏ i, h i (k i) t), by fun_prop⟩

/-- The input factors are integrable after the time supremum. This statement
uses a majorant, allowing arbitrary changes on one null set per input slot. -/
structure Factors (m : Measure ℝ) (h : Fin n → ℝ → C(T, ℝ))
    (g : Fin n → ℝ → ℝ) : Prop where
  measurable : ∀ i t, Measurable (fun x => h i x t)
  integrable : ∀ i, Integrable (g i) m
  bounds : ∀ i, ∀ᵐ x ∂m, ∀ t, 0 ≤ h i x t ∧ h i x t ≤ g i x

variable {h : Fin n → ℝ → C(T, ℝ)} {g : Fin n → ℝ → ℝ}

omit [SigmaFinite m] in
theorem Factors.product_measurable [T2Space T] (hf : Factors m h g) (K : CompactExhaustion T) (j : ℕ) :
    AEStronglyMeasurable (fun k => (productPath h k).restrict (K j)) μₙ := by
  apply Measurable.aestronglyMeasurable
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun k : Fin n → ℝ => ((∏ i, h i (k i) t.val : ℝ) : ℂ))
  refine Complex.measurable_ofReal.comp (f := fun k : Fin n → ℝ => ∏ i, h i (k i) t.val) ?_
  exact Finset.measurable_prod _ (f := fun i (k : Fin n → ℝ) => h i (k i) t.val)
    (fun i _ => (hf.measurable i t.val).comp (measurable_pi_apply i))

omit [SecondCountableTopology T] in
theorem Factors.product_bound (hf : Factors m h g) :
    ∀ᵐ k ∂μₙ, ∀ i t, 0 ≤ h i (k i) t ∧ h i (k i) t ≤ g i (k i) :=
  ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => m) i).ae (hf.bounds i)

omit [SecondCountableTopology T] in
theorem Factors.product_control [Nonempty T] (hf : Factors m h g)
    (K : CompactExhaustion T) (j : ℕ) :
    ∀ᵐ k ∂μₙ, ‖(productPath h k).restrict (K j)‖ ≤ ∏ i, g i (k i) := by
  filter_upwards [hf.product_bound] with k hk
  obtain ⟨t₀⟩ := ‹Nonempty T›
  apply (ContinuousMap.norm_le _ (Finset.prod_nonneg
    (fun i _ => (hk i t₀).1.trans (hk i t₀).2))).mpr
  intro t
  change ‖((∏ i, h i (k i) t.val : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (hk i t.val).1)]
  exact Finset.prod_le_prod₀ (fun i _ => (hk i t.val).1) (fun i _ => (hk i t.val).2)

/-- A convolution representative with continuous parameter paths. The equality to
the Radon–Nikodym density is at each fixed time. The separate real-valued set
integral identity specifies the same representative even without positivity. -/
structure StarPath (m : Measure ℝ) (h : Fin n → ℝ → C(T, ℝ)) (R : ℝ → C(T, ℝ)) : Prop where
  integrable : ∀ t, Integrable (fun x => R x t) m
  sets : ∀ t, ∀ s : Set ℝ, MeasurableSet s →
    (∫ x in s, R x t ∂m) =
      ∫ k in (fun k : Fin n → ℝ => ∑ i, k i) ⁻¹' s,
        ∏ i, h i (k i) t ∂Measure.pi (fun _ : Fin n => m)
  nonneg : ∀ᵐ x ∂m, ∀ t, 0 ≤ R x t
  density : ∀ t, (fun x => ENNReal.ofReal (R x t)) =ᵐ[m]
    star m (fun i x => ENNReal.ofReal (h i x t))

/-- Construct a simultaneous representative for a genuinely varying right side
by pushing the product, rather than taking a supremum of the factors. -/
theorem Factors.star_path [Nonempty T] [T2Space T] (hf : Factors m h g)
    (hm : FrequencyMeasure m) (K : CompactExhaustion T) :
    ∃ R : ℝ → C(T, ℝ), StarPath m h R := by
  obtain ⟨H, hH, _⟩ := path_push hm K (hf.product_measurable K)
    hf.integrable (hf.product_control K)
  let R : ℝ → C(T, ℝ) := fun x =>
    ⟨fun t => (H x t).re, Complex.continuous_re.comp (H x).continuous⟩
  have hi (t : T) : Integrable (fun x => R x t) m :=
    Complex.reCLM.integrable_comp (hH.output t)
  have hp (t : T) : Integrable (fun k : Fin n → ℝ => ∏ i, h i (k i) t) μₙ := by
    simpa [productPath, Function.comp_def, -Complex.ofReal_prod] using Complex.reCLM.integrable_comp (hH.input t)
  have hpos (t : T) : 0 ≤ᵐ[μₙ] (fun k => ∏ i, h i (k i) t) := by
    filter_upwards [hf.product_bound] with k hk using Finset.prod_nonneg (fun i _ => (hk i t).1)
  have hs (t : T) (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ x in s, R x t ∂m) = ∫ k in (fun k : Fin n → ℝ => ∑ i, k i) ⁻¹' s,
        ∏ i, h i (k i) t ∂μₙ := by
    have he := represents_of_tests (hH.tests t) s hs
    have he' := congrArg (fun z : ℂ => Complex.reCLM z) he
    rw [← Complex.reCLM.integral_comp_comm (hH.output t).integrableOn,
      ← Complex.reCLM.integral_comp_comm (hH.input t).integrableOn] at he'
    simpa [R, productPath, -Complex.ofReal_prod] using he'
  have hn (t : T) : 0 ≤ᵐ[m] (fun x => R x t) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (hi t)
    intro s hs' _
    rw [hs t s hs']
    exact integral_nonneg_of_ae (ae_restrict_of_ae (hpos t))
  refine ⟨R, hi, hs, simultaneous (L := fun _ => 0) (R := R) hn, ?_⟩
  intro t
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (ENNReal.measurable_ofReal.comp_aemeasurable (hi t).1.aemeasurable)
    (Measure.measurable_rnDeriv _ _).aemeasurable ?_
  intro s hs' _
  rw [hm.setLIntegral_star _ hs',
    ← ofReal_integral_eq_lintegral_ofReal (hi t).integrableOn (ae_restrict_of_ae (hn t)),
    hs t s hs', ofReal_integral_eq_lintegral_ofReal (hp t).integrableOn
      (ae_restrict_of_ae (hpos t))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.product_bound] with k hk using
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hk i t).1)

variable {M : (Fin n → ℝ) → C(T, E)} {G : ℝ → C(T, E)} {R : ℝ → C(T, ℝ)}

omit [CompleteSpace E] in
/-- Simultaneous seminorm estimate with both sides at t, before any supremum
is taken. This applies to any continuous-path version of the scalar convolution. -/
theorem PathOutput.le_star (out : PathOutput m M G) (hf : Factors m h g)
    (hr : StarPath m h R) (p : Seminorm ℝ E) (hp : Continuous p)
    (hb : ∀ t, ∀ᵐ k ∂μₙ, p (M k t) ≤ ∏ i, h i (k i) t) :
    ∀ᵐ x ∂m, ∀ t, p (G x t) ≤ R x t := by
  let L : ℝ → C(T, ℝ) := fun x => ⟨fun t => p (G x t), hp.comp (G x).continuous⟩
  apply simultaneous (L := L) (R := R)
  intro t
  have h' := out.bounds t p hp (fun i x => ENNReal.ofReal (h i x t)) (by
    filter_upwards [hb t, hf.product_bound] with k hk hb'
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hb' i t).1)]
    exact ENNReal.ofReal_le_ofReal hk)
  filter_upwards [h', hr.density t, hr.nonneg] with x hx he hn
  exact (ENNReal.ofReal_le_ofReal_iff (hn t)).mp (hx.trans_eq he.symm)

/-- Full variable-majorant statement in Remark 3.2. G is chosen before the
majorants. For each family h, a single continuous version of its convolution
works for all continuous seminorm estimates, with one exceptional set per
estimate. The Fourier phases are particular bounded tests in `PathOutput`. -/
theorem parameter_push [Nonempty T] [T2Space T] (hm : FrequencyMeasure m)
    (K : CompactExhaustion T)
    (hM : ∀ j, AEStronglyMeasurable (fun k => (M k).restrict (K j)) μₙ)
    (hg : ∀ i, Integrable (g i) m)
    (hbound : ∀ j, ∀ᵐ k ∂μₙ, ‖(M k).restrict (K j)‖ ≤ ∏ i, g i (k i)) :
    ∃ G : ℝ → C(T, E), PathOutput m M G ∧
      (∀ j, Integrable (fun k => (G k).restrict (K j)) m) ∧
      ∀ (h : Fin n → ℝ → C(T, ℝ)) (u : Fin n → ℝ → ℝ), Factors m h u →
        ∃ R : ℝ → C(T, ℝ), StarPath m h R ∧
          ∀ p : Seminorm ℝ E, Continuous p →
            (∀ t, ∀ᵐ k ∂μₙ, p (M k t) ≤ ∏ i, h i (k i) t) →
            ∀ᵐ x ∂m, ∀ t, p (G x t) ≤ R x t := by
  obtain ⟨G, out, hi⟩ := path_push hm K hM hg hbound
  refine ⟨G, out, hi, ?_⟩
  intro h u hf
  obtain ⟨R, hr⟩ := hf.star_path hm K
  exact ⟨R, hr, fun p hp hb => out.le_star hf hr p hp hb⟩

/-! ## Compound weights

For each fixed t, split A(t) among the slots and use the same polynomial
weight and analytic radius in every slot. Only then take suprema. The
scalar and analytic weights may be completely arbitrary functions of time.
The scale λ is continuous, as in Remark 3.2. -/

/-- The polynomial and exponential frequency weights in Sections 3 and 5. -/
def profile (d : ℕ) (a r k : ℝ) : ℝ :=
  (1 + a * |k|)^d * Real.exp (r * |k|)

theorem profile_nonneg (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (r k : ℝ) :
    0 ≤ profile d a r k := by unfold profile; positivity

theorem profile_add (d : ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (x y : ℝ) :
    profile d a r (x + y) ≤ profile d a r x * profile d a r y := by
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hadd : 1 + a * |x + y| ≤ (1 + a * |x|) * (1 + a * |y|) := by
    linarith [mul_le_mul_of_nonneg_left (abs_add_le x y) ha,
      show 0 ≤ a * |x| * (a * |y|) by positivity]
  unfold profile
  rw [mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _), ← mul_pow, ← Real.exp_add, ← mul_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hadd d)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le x y) hr))
    (by positivity) (by positivity)

theorem profile_sum (d : ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (k : Fin n → ℝ) (s : Finset (Fin n)) :
    profile d a r (∑ i ∈ s, k i) ≤ ∏ i ∈ s, profile d a r (k i) := by
  induction s using Finset.induction_on with
  | empty => simp [profile]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (profile_add d ha hr _ _).trans
      (mul_le_mul_of_nonneg_left ih (profile_nonneg d ha _ _))

/-- The quadratic weight in `TimeWeight` is the d = 2 case. -/
theorem profile_two (a r k : ℝ) : profile 2 a r k = TimeWeight.weight r a k :=
  mul_comm _ _

/-- The linear weight at unit scale is used after composition in T₆. -/
theorem profile_one (r k : ℝ) : profile 1 1 r k = TimeWeight.horizontal r k := by
  simp [profile, TimeWeight.horizontal, mul_comm]

/-- Multiplicative allocation of the scalar factor, with the same time in
all slots. For example A = W⁻¹ may be assigned to one slot and 1 to the rest. -/
theorem profile_allocate (d : ℕ) {a r A : ℝ} {U : Fin n → ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : ∀ i, 0 ≤ U i) (hs : A ≤ ∏ i, U i)
    (k : Fin n → ℝ) :
    ENNReal.ofReal (A * profile d a r (∑ i, k i)) ≤
      ∏ i, ENNReal.ofReal (U i * profile d a r (k i)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun i _ => mul_nonneg (hu i) (profile_nonneg d ha _ _)), Finset.prod_mul_distrib]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul hs (profile_sum d ha hr k _)
    (profile_nonneg d ha _ _) (Finset.prod_nonneg fun i _ => hu i))

/-- Weighted density, with the supremum inside the frequency integral. -/
def composite (d : ℕ) (a A r : T → ℝ) (f : ℝ → C(T, ℝ)) (k : ℝ) : ℝ≥0∞ :=
  ⨆ t, ENNReal.ofReal (f k t) * ENNReal.ofReal (A t * profile d (a t) (r t) k)

/-- Absorb the continuous polynomial factor into the coefficient path.
The remaining weights are handled by the countable graph argument. -/
def polynomialPath (d : ℕ) {a : T → ℝ} (ha : Continuous a)
    (f : ℝ → C(T, ℝ)) (k : ℝ) : C(T, ℝ) :=
  ⟨fun t => f k t * (1 + a t * |k|)^d, by fun_prop⟩

omit [SecondCountableTopology T] in
theorem allocated_eq (d : ℕ) {a : T → ℝ} (ha : Continuous a) (ha₀ : ∀ t, 0 ≤ a t)
    (A r : T → ℝ) (f : ℝ → C(T, ℝ)) (k : ℝ) (t : T) :
    ENNReal.ofReal (f k t) * ENNReal.ofReal (A t * profile d (a t) (r t) k) =
    ENNReal.ofReal (polynomialPath d ha f k t) * radiusWeight (A t) (r t) k := by
  have h : 0 ≤ (1 + a t * |k|)^d := by have := ha₀ t; positivity
  change _ = ENNReal.ofReal (f k t * (1 + a t * |k|)^d) * _
  unfold profile radiusWeight
  rw [ENNReal.ofReal_mul' h, mul_assoc, ← ENNReal.ofReal_mul h, mul_left_comm (A t)]

theorem measurable_composite (d : ℕ) {a : T → ℝ} (ha : Continuous a)
    (ha₀ : ∀ t, 0 ≤ a t) (A r : T → ℝ) {f : ℝ → C(T, ℝ)}
    (hf : ∀ t, Measurable (fun k => f k t)) :
    Measurable (composite d a A r f) := by
  unfold composite
  simp_rw [allocated_eq d ha ha₀ A r]
  apply measurable_weighted_sup
  intro t
  exact (hf t).mul (show Measurable (fun k : ℝ => (1 + a t * |k|)^d) by fun_prop)

variable {a A r : T → ℝ} {U : Fin n → T → ℝ} {f : ℝ → C(T, ℝ)}

/-- Time-dependent n-fold convolution estimate for the full weight
A(t) exp(r(t)|k|) (1+λ(t)|k|)^d. Neither A, r nor U need be measurable in t. -/
theorem composite_star (hm : FrequencyMeasure m) (d : ℕ)
    (ha : Continuous a) (ha₀ : ∀ t, 0 ≤ a t) (hr : ∀ t, 0 ≤ r t)
    (hu : ∀ i t, 0 ≤ U i t) (hs : ∀ t, A t ≤ ∏ i, U i t)
    (hh : ∀ i t, Measurable (fun x => h i x t))
    (hb : ∀ t, (fun x => ENNReal.ofReal (f x t)) ≤ᵐ[m]
      star m (fun i x => ENNReal.ofReal (h i x t))) :
    composite d a A r f ≤ᵐ[m] star m (fun i => composite d a (U i) r (h i)) := by
  let B := star m (fun i => composite d a (U i) r (h i))
  have hs' : ∀ t, ∀ᵐ x ∂m, ENNReal.ofReal (polynomialPath d ha f x t) *
      radiusWeight (A t) (r t) x ≤ B x := by
    intro t
    let w := fun k => ENNReal.ofReal (A t * profile d (a t) (r t) k)
    have hw : Measurable w := by unfold w profile; fun_prop
    have hprod : ∀ᵐ k ∂μₙ,
        (∏ i, ENNReal.ofReal (h i (k i) t)) * w (∑ i, k i) ≤
          ∏ i, composite d a (U i) r (h i) (k i) := by
      refine ae_of_all _ fun k => ?_
      have he := profile_allocate d (ha₀ t) (hr t) (fun i => hu i t) (hs t) k
      refine (mul_le_mul_right he _).trans ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ => le_iSup
        (fun s => ENNReal.ofReal (h i (k i) s) *
          ENNReal.ofReal (U i s * profile d (a s) (r s) (k i))) t
    have hw' := hm.weighted_star (f := fun i x => ENNReal.ofReal (h i x t))
      (g := fun i => composite d a (U i) r (h i)) (fun i => (hh i t).ennreal_ofReal) hw hprod
    filter_upwards [hb t, hw'] with k hk hk'
    rw [← allocated_eq d ha ha₀ A r]
    exact (mul_le_mul_left hk _).trans hk'
  filter_upwards [simultaneous_weights A r hs'] with k hk
  apply iSup_le
  intro t
  rw [allocated_eq d ha ha₀ A r]
  exact hk t

/-- Total mass of a nonnegative n-fold convolution, with extended values. -/
theorem star_mass (hm : FrequencyMeasure m) {l : Fin n → ℝ → ℝ≥0∞}
    (hl : ∀ i, Measurable (l i)) :
    (∫⁻ x, star m l x ∂m) = ∏ i, ∫⁻ x, l i x ∂m := by
  have hu (v : ℝ → ℝ≥0∞) : m.withDensity v univ = ∫⁻ x, v x ∂m := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  induction n with
  | zero =>
    rw [← hu, hm.star_empty]
    simp
  | succ n ih =>
    rw [← hu, hm.star_cons hl, Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, hu, hu,
      ih (fun i => hl i.succ), Fin.prod_univ_succ]

/-- The L¹ inequality keeps every supremum inside its own frequency integral. -/
theorem composite_mass (hm : FrequencyMeasure m) (d : ℕ)
    (ha : Continuous a) (ha₀ : ∀ t, 0 ≤ a t) (hr : ∀ t, 0 ≤ r t)
    (hu : ∀ i t, 0 ≤ U i t) (hs : ∀ t, A t ≤ ∏ i, U i t)
    (hh : ∀ i t, Measurable (fun x => h i x t))
    (hb : ∀ t, (fun x => ENNReal.ofReal (f x t)) ≤ᵐ[m]
      star m (fun i x => ENNReal.ofReal (h i x t))) :
    (∫⁻ x, composite d a A r f x ∂m) ≤
      ∏ i, ∫⁻ x, composite d a (U i) r (h i) x ∂m :=
  (lintegral_mono_ae (composite_star hm d ha ha₀ hr hu hs hh hb)).trans_eq
    (star_mass hm (fun i => measurable_composite d ha ha₀ (U i) r (hh i)))


omit [CompleteSpace E] in
/-- Apply the compound weight to the actual output of the Banach-valued
pushforward. The underlying estimate here is on the input M, before summing
the frequencies. -/
theorem PathOutput.composite_mass (out : PathOutput m M G) (hf : Factors m h g)
    (hm : FrequencyMeasure m) (p : Seminorm ℝ E) (hp : Continuous p)
    (hb : ∀ t, ∀ᵐ k ∂μₙ, p (M k t) ≤ ∏ i, h i (k i) t)
    (d : ℕ) (ha : Continuous a) (ha₀ : ∀ t, 0 ≤ a t) (hr : ∀ t, 0 ≤ r t)
    (hu : ∀ i t, 0 ≤ U i t) (hs : ∀ t, A t ≤ ∏ i, U i t) :
    (∫⁻ x, composite d a A r (fun k => ⟨fun t => p (G k t), hp.comp (G k).continuous⟩) x ∂m) ≤
      ∏ i, ∫⁻ x, composite d a (U i) r (h i) x ∂m := by
  apply Gsqg.VariableBounds.composite_mass hm d ha ha₀ hr hu hs hf.measurable
  intro t
  refine out.bounds t p hp _ ?_
  filter_upwards [hb t, hf.product_bound] with k hk hb'
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hb' i t).1)]
  exact ENNReal.ofReal_le_ofReal hk

/-! ## The dependence on λ and the inputs in Lemma 3.6

Continuity of the coefficients is assumed only on the profile. When the
shifted argument is outside the profile, the kernel including the cutoff
vanishes. At a zero of that kernel, a uniform bound on the difference
factors suffices for continuity. -/

section Multilinear
open Gsqg.Multilinear
open scoped Topology

variable {s : Finset (Fin n)} {D : Set ℝ} {α C : ℝ}
    {L : ℝ → ℝ × ℝ → ℂ} {b : T → Fin n → ℝ → ℝ → ℂ} {B : T → Fin n → ℝ → ℝ}

/-- The time-dependent input hypotheses of (3.19), where b gives the
individual Fourier modes and g provides the integrated time suprema. -/
structure Family (m : Measure ℝ) (s : Finset (Fin n)) (D : Set ℝ) (α C : ℝ)
    (L : ℝ → ℝ × ℝ → ℂ) (a : T → ℝ) (b : T → Fin n → ℝ → ℝ → ℂ)
    (B : T → Fin n → ℝ → ℝ) (g : Fin n → ℝ → ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt : α < 1
  scale : Continuous a
  inputs : ∀ t, ∀ y ∈ D, Inputs m s (a t) y D (b t) (B t)
  kernel : ∀ y ∈ D, KernelBound (Fintype.card (Fin n)) α C y D (L y)
  coefficients : ∀ i k, ContinuousOn (fun u : T × ℝ => b u.1 i k u.2) (univ ×ˢ D)
  heights : ∀ z, ContinuousOn (fun y => L y z) D
  sup : ∀ i k t, weight s (a t) (B t) i k ≤ g i k
  integrable : ∀ i, Integrable (g i) m

variable (H : Family m s D α C L a b B g)
include H

omit [SecondCountableTopology T] [SigmaFinite m] in
theorem Family.weight_bounds (t : T) (y : D) (i : Fin n) (k : ℝ) :
    0 ≤ B t i k ∧ B t i k ≤ weight s (a t) (B t) i k ∧
    weight s (a t) (B t) i k ≤ g i k := by
  have hi := H.inputs t y y.property
  have hb := (norm_nonneg _).trans (hi.bound i k y y.property)
  refine ⟨hb, ?_, H.sup i k t⟩
  unfold weight
  split
  · have := hi.scale
    exact le_mul_of_one_le_left hb (by simp; positivity)
  · exact le_rfl

omit [SecondCountableTopology T] [SigmaFinite m] in
/-- Joint continuity in time and height of the physical integrand at a
fixed tuple of frequencies, including the zero set of the cutoff. -/
theorem Family.continuous_integrand (k : Fin n → ℝ) (z : ℝ × ℝ) :
    ContinuousOn (fun u : T × ℝ => integrand (L u.2) (a u.1) 0 u.2 (b u.1) k z)
      (univ ×ˢ D) := by
  intro u hu
  have hl : Tendsto (fun v : T × ℝ => L v.2 z) (𝓝[univ ×ˢ D] u) (𝓝 (L u.2 z)) :=
    ((H.heights z).comp continuous_snd.continuousOn (show MapsTo Prod.snd ((univ : Set T) ×ˢ D) D from fun _ hv => hv.2)) u hu
  change Tendsto (fun v => integrand (L v.2) (a v.1) 0 v.2 (b v.1) k z)
    (𝓝[univ ×ˢ D] u) (𝓝 (integrand (L u.2) (a u.1) 0 u.2 (b u.1) k z))
  by_cases hz : L u.2 z = 0
  · rw [show integrand (L u.2) (a u.1) 0 u.2 (b u.1) k z = 0 by simp [integrand, hz]]
    let d := ∏ i, 2 * g i (k i)
    refine squeeze_zero_norm' (a := fun v => ‖L v.2 z‖ * d) ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun v hv => ?_
      rw [integrand, norm_mul, norm_prod]
      by_cases hvz : L v.2 z = 0
      · simp [hvz]
      have hi := H.inputs v.1 v.2 hv.2
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
      have h := H.weight_bounds v.1 ⟨v.2, hv.2⟩ i (k i)
      exact (delta_free (hi.bound i (k i) _ hv.2)
        (hi.bound i (k i) _ ((H.kernel _ hv.2).support z hvz))).trans
          (mul_le_mul_of_nonneg_left (h.2.1.trans h.2.2) (by norm_num))
    · simpa only [hz, norm_zero, zero_mul] using hl.norm.mul_const d
  have hshift : Tendsto (fun v : T × ℝ => (v.1, v.2 - z.2))
      (𝓝[univ ×ˢ D] u) (𝓝[univ ×ˢ D] (u.1, u.2 - z.2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous
      (fun v : T × ℝ => (v.1, v.2 - z.2)) by fun_prop).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hl.eventually_ne hz] with v hv hvz
    exact ⟨mem_univ _, (H.kernel v.2 hv.2).support z hvz⟩
  refine hl.mul (tendsto_finsetProd _ (fun i _ => ?_))
  have h₁ := (H.coefficients i (k i) u hu).tendsto
  have h₂ := (H.coefficients i (k i) (u.1, u.2-z.2)
    ⟨mem_univ _, (H.kernel _ hu.2).support z hz⟩).tendsto.comp hshift
  have ha := H.scale
  have hc : Continuous (fun v : T × ℝ => phase (k i * (0 - a v.1 * z.1))) := by
    unfold phase
    fun_prop
  exact (tendsto_const_nhds.mul h₁).sub (hc.continuousWithinAt.tendsto.mul h₂)

omit [SigmaFinite m] in
/-- Continuity of the actual coefficient in (3.19) by the product-frequency
majorant of Lemma 3.6. The dominating function is independent of both variables. -/
theorem Family.continuous_mode (k : Fin n → ℝ) :
    Continuous (fun u : T × D => mode (L u.2) (a u.1) u.2 (b u.1) k) := by
  let F := fun (u : T × ℝ) z => integrand (L u.2) (a u.1) 0 u.2 (b u.1) k z
  have hi := ((majorant_integrable H.alpha_pos H.alpha_lt).const_mul
    (C * 8 ^ Fintype.card (Fin n))).const_mul (∏ i, g i (k i))
  have hc : ContinuousOn (fun u : T × ℝ => ∫ z, F u z ∂strip) (univ ×ˢ D) := by
    refine continuousOn_of_dominated (F := F)
      (fun u hu => (mode_estimate 0 H.alpha_pos H.alpha_lt (H.inputs u.1 u.2 hu.2)
        (H.kernel _ hu.2) k).1.aestronglyMeasurable) ?_ hi
      (Eventually.of_forall fun z => H.continuous_integrand k z)
    intro u hu
    refine Eventually.of_forall fun z => ?_
    have hc := (H.kernel _ hu.2).nonneg
    refine (integrand_bound 0 H.alpha_pos (H.inputs u.1 u.2 hu.2)
      (H.kernel _ hu.2) k z).trans ?_
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ ?_ (fun i _ => H.sup i _ _)) ?_
    · intro i _
      have hh := H.weight_bounds u.1 ⟨u.2, hu.2⟩ i (k i)
      exact hh.1.trans hh.2.1
    · exact mul_nonneg (by positivity) (majorant_nonneg _ _)
  have he := hc.comp_continuous (f := fun u : T × D => (u.1, (u.2 : ℝ)))
    (by fun_prop) (fun u => ⟨mem_univ _, u.2.property⟩)
  simpa [F, Function.comp_def, integral_mode, phase] using he

/-- The time path in the space of continuous profiles, at fixed frequencies. -/
def Family.modes (H : Family m s D α C L a b B g) (k : Fin n → ℝ) : C(T, C(D, ℂ)) :=
  ContinuousMap.curry ⟨_, H.continuous_mode k⟩

variable [T2Space T] [CompactSpace D]

omit [SigmaFinite m] in
/-- The compact-time restrictions have the required Bochner measurability.
This follows from the scalar section integrals by two applications of the
continuous-map Borel criterion. -/
theorem Family.modes_measurable (K : CompactExhaustion T) (j : ℕ) :
    AEStronglyMeasurable (fun k => (H.modes k).restrict (K j)) μₙ := by
  apply Measurable.aestronglyMeasurable
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  change Measurable (fun k => mode (L y) (a t.val) y (b t.val) k)
  have hi : StronglyMeasurable (fun k =>
      ∫ z, integrand (L y) (a t.val) 0 y (b t.val) k z ∂strip) :=
    (integrand_measurable (a t.val) 0 y (H.kernel y y.property).measurable
    (H.inputs t.val y y.property).measurable).stronglyMeasurable.integral_prod_right
  simpa [Function.uncurry, integral_mode, phase] using hi.measurable

variable [Nonempty T] [Nonempty D]

/-- Time-dependent Lemma 3.6. The output is the pushforward of the actual
multilinear Fourier kernel, with integrability in both supremum norms on
each compact time interval. The multiplicative kernel mass is charged to
one input factor to meet the product hypothesis of Lemma 3.1. -/
theorem Family.mode_path (hm : FrequencyMeasure m) (K : CompactExhaustion T) :
    ∃ G : ℝ → C(T, C(D, ℂ)), PathOutput m H.modes G ∧
      ∀ j, Integrable (fun k => (G k).restrict (K j)) m := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨y₀⟩ := ‹Nonempty D›
  have hc := (H.kernel y₀ y₀.property).nonneg
  have hn := (H.inputs t₀ y₀ y₀.property).two_free
  rw [Fintype.card_fin] at hn
  let j₀ : Fin n := ⟨0, by omega⟩
  let q := C * 8 ^ Fintype.card (Fin n) * ∫ z, majorant α z ∂strip
  have hq : 0 ≤ q := mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg α))
  let v := fun i k => (if j₀ = i then q else 1) * g i k
  have hv : ∀ i, Integrable (v i) m := fun i => (H.integrable i).const_mul _
  apply path_push hm K (H.modes_measurable K) hv
  intro j
  refine ae_of_all _ fun k => ?_
  have hpos (t : T) (y : D) (i : Fin n) : 0 ≤ weight s (a t) (B t) i (k i) := by
    have hb := H.weight_bounds t y i (k i)
    exact hb.1.trans hb.2.1
  have hg : 0 ≤ ∏ i, g i (k i) :=
    Finset.prod_nonneg (fun i _ => (hpos t₀ y₀ i).trans (H.sup i _ _))
  unfold v
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq j₀ (fun _ => q), mul_comm q]
  apply (ContinuousMap.norm_le _ (mul_nonneg hg hq)).mpr
  intro t
  apply (ContinuousMap.norm_le _ (mul_nonneg hg hq)).mpr
  intro y
  exact (mode_estimate 0 H.alpha_pos H.alpha_lt (H.inputs t.val y y.property)
    (H.kernel y y.property) k).2.trans (mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ => hpos t.val y i) (fun i _ => H.sup i _ _)) hq)

omit [T2Space T] [Nonempty T] [Nonempty D] in
/-- Fourier inversion of the same path G at every time and every height.
Apply this after `mode_path` to obtain the physical expression of (3.20). -/
theorem Family.inversion {G : ℝ → C(T, C(D, ℂ))} (out : PathOutput m H.modes G)
    (x : ℝ) (t : T) (y : D) :
    (∫ k, phase (k * x) * G k t y ∂m) =
      ∫ z, L y z * ∏ i, (inverse m (b t i) x y -
        inverse m (b t i) (x - a t * z.1) ((y : ℝ) - z.2)) ∂strip := by
  let φ := fun k => phase (k * x)
  have hφ : Measurable φ := by unfold φ phase; fun_prop
  have hφb : ∀ k, ‖φ k‖ ≤ 1 := fun k => (norm_phase _).le
  have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  have hi : Integrable (fun k => φ (∑ i, k i) • H.modes k t) μₙ :=
    (out.input t).bdd_smul (φ := fun k : Fin n → ℝ => φ (∑ i, k i)) 1
      (hφ.comp hS).aestronglyMeasurable (ae_of_all _ fun k => hφb _)
  have ho : Integrable (fun k => φ k • G k t) m :=
    (out.output t).bdd_smul (φ := φ) 1 hφ.aestronglyMeasurable (ae_of_all _ hφb)
  have he := congrArg (fun f : C(D, ℂ) => f y) (out.tests t φ hφ hφb)
  rw [ContinuousMap.integral_apply hi y, ContinuousMap.integral_apply ho y] at he
  exact he.symm.trans (Gsqg.Multilinear.inversion x H.alpha_pos H.alpha_lt
    (H.inputs t y y.property) (H.kernel y y.property)).2.2


/-- Remark 3.2 applied to the actual mode in Lemma 3.6. The two free slots
carry just B and the other slots carry (1+λ(t)|k|)B. Put the constant
from the physical kernel integral in any chosen slot j₀. The same G from
`mode_path` and `inversion` satisfies the pointwise estimates at all times
and the compound-weight inequality for any admissible allocation. -/
theorem Family.mode_estimates {G : ℝ → C(T, C(D, ℂ))} (out : PathOutput m H.modes G)
    (hm : FrequencyMeasure m) (K : CompactExhaustion T) (j₀ : Fin n)
    (hc : ∀ i k, Continuous (fun t => B t i k))
    (hb : ∀ i t, Measurable (B t i)) :
    ∃ (w : Fin n → ℝ → C(T, ℝ)) (R : ℝ → C(T, ℝ)),
      (∀ i k t, w i k t =
        (if j₀ = i then C * 8 ^ n * ∫ z, majorant α z ∂strip else 1) *
          weight s (a t) (B t) i k) ∧
      StarPath m w R ∧ (∀ᵐ k ∂m, ∀ t, ‖G k t‖ ≤ R k t) ∧
      ∀ (d : ℕ) (A r : T → ℝ) (U : Fin n → T → ℝ),
        (∀ t, 0 ≤ r t) → (∀ i t, 0 ≤ U i t) → (∀ t, A t ≤ ∏ i, U i t) →
        (∫⁻ x, composite d a A r (fun k =>
          ⟨fun t => ‖G k t‖, (G k).continuous.norm⟩) x ∂m) ≤
          ∏ i, ∫⁻ x, composite d a (U i) r (w i) x ∂m := by
  obtain ⟨y₀⟩ := ‹Nonempty D›
  have hC := (H.kernel _ y₀.property).nonneg
  let q := C * 8 ^ n * ∫ z, majorant α z ∂strip
  have hq : 0 ≤ q := mul_nonneg (by positivity) (integral_nonneg (majorant_nonneg α))
  let u := fun i => if j₀ = i then q else 1
  have hu (i) : 0 ≤ u i := by unfold u; split <;> positivity
  have hw (i k) : Continuous (fun t => u i * weight s (a t) (B t) i k) := by
    have ha := H.scale
    by_cases hi : i ∈ s <;> simp only [weight, hi, ↓reduceIte] <;> fun_prop
  let w : Fin n → ℝ → C(T, ℝ) := fun i k => ⟨_, hw i k⟩
  have hf : Factors m w (fun i k => u i * g i k) := by
    refine ⟨?_, fun i => (H.integrable i).const_mul _, ?_⟩
    · intro i t
      change Measurable (fun k => u i * weight s (a t) (B t) i k)
      by_cases hi : i ∈ s <;> simp only [weight, hi, ↓reduceIte] <;> fun_prop
    · intro i
      refine ae_of_all _ fun k t => ?_
      have hh := H.weight_bounds t y₀ i k
      exact ⟨mul_nonneg (hu i) (hh.1.trans hh.2.1), mul_le_mul_of_nonneg_left hh.2.2 (hu i)⟩
  have hmw (t : T) : ∀ᵐ k ∂μₙ, ‖H.modes k t‖ ≤ ∏ i, w i (k i) t := by
    refine ae_of_all _ fun k => ?_
    change ‖H.modes k t‖ ≤ ∏ i, (if j₀ = i then q else 1) * weight s (a t) (B t) i (k i)
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq j₀ (fun _ => q), mul_comm q]
    have hpos : 0 ≤ ∏ i, weight s (a t) (B t) i (k i) := by
      apply Finset.prod_nonneg
      intro i _
      have hh := H.weight_bounds t y₀ i (k i)
      exact hh.1.trans hh.2.1
    apply (ContinuousMap.norm_le _ (mul_nonneg hpos hq)).mpr
    intro y
    have he := (mode_estimate 0 H.alpha_pos H.alpha_lt (H.inputs t y y.property)
      (H.kernel y y.property) k).2
    rw [Fintype.card_fin] at he
    exact he
  obtain ⟨R, hR⟩ := hf.star_path hm K
  refine ⟨w, R, fun _ _ _ => rfl, hR, ?_, ?_⟩
  · exact out.le_star hf hR (normSeminorm ℝ C(D, ℂ)) continuous_norm hmw
  · intro d A r U hr hu hs
    exact out.composite_mass hf hm (normSeminorm ℝ C(D, ℂ)) continuous_norm hmw
      d H.scale (fun t => (H.inputs t y₀ y₀.property).scale) hr hu hs

end Multilinear
end Gsqg.VariableBounds
