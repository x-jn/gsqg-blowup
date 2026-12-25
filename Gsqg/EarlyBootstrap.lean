module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The early strip bootstrap

Scalar estimates for Lemma 5.10 (`st:early`) in §5.9.
The highest spatial derivative is bounded on each interval of local construction.
No continuity in time of its supremum over the plane is needed.
-/

noncomputable section
open MeasureTheory Set

namespace Gsqg.EarlyBootstrap

/-- The supremum of a bounded continuous spatial slice may be taken on a
countable dense set. Only pointwise measurability in time is needed. -/
theorem measurable_spatialSup {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace Z] {f : Z → X → ℝ}
    (ht : ∀ x, Measurable fun t => f t x) (hx : ∀ t, Continuous (f t))
    (hb : ∀ t, BddAbove (range (f t))) :
    Measurable fun t => ⨆ x, f t x := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD.to_subtype
  have e : (fun t => ⨆ x, f t x) = fun t => ⨆ x : D, f t x := by
    funext t
    exact (hDense.ciSup (hx t) (hb t)).symm
  rw [e]
  exact Measurable.iSup (f := fun (x : D) t => f t x) fun x => ht x

/-- Mixed derivatives through order m. -/
abbrev Jet (m : ℕ) :=
  {k : Fin (m + 1) × Fin (m + 1) // k.1.val + k.2.val ≤ m}

/-- Here `p` denotes p₁ and `P` the running maximum π. -/
def weight {m : ℕ} (N p P : ℝ) (k : Jet m) : ℝ :=
  ((N * P) ^ k.val.2.val)⁻¹ * p ^ k.val.1.val

/-- The weighted norm [u] in `st:early`, where D holds all mixed derivatives. -/
def jetNorm {m : ℕ} {Z : Type*} (N : ℝ) (p P : Z → ℝ)
    (D : Jet m → Z → ℝ × ℝ → ℝ) (t : Z) : ℝ :=
  ⨆ k, weight N (p t) (P t) k * (⨆ x, |D k t x|)

/-- Measurability of [u], also for times indexed by a closed interval.
An antitone running maximum on that subtype is measurable. -/
theorem measurable_jetNorm {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    {N : ℝ} {p P : Z → ℝ} {D : Jet m → Z → ℝ × ℝ → ℝ}
    (hp : Measurable p) (hP : Measurable P)
    (ht : ∀ k x, Measurable fun t => D k t x) (hx : ∀ k t, Continuous (D k t))
    (hb : ∀ k t, BddAbove (range fun x => |D k t x|)) :
    Measurable (jetNorm N p P D) := by
  unfold jetNorm
  refine Measurable.iSup (f := fun k t => weight N (p t) (P t) k * (⨆ x, |D k t x|)) ?_
  intro k
  have hw : Measurable fun t => weight N (p t) (P t) k := by
    unfold weight
    fun_prop
  exact hw.mul (measurable_spatialSup (f := fun t x => |D k t x|)
    (fun x => continuous_abs.measurable.comp (ht k x)) (fun t => (hx k t).abs) (hb k))

theorem weight_pos {m : ℕ} {N p P : ℝ} (hN : 0 < N) (hp : 0 < p) (hP : 0 < P)
    (k : Jet m) : 0 < weight N p P k := by
  unfold weight
  positivity

theorem jetNorm_nonneg {m : ℕ} {Z : Type*} {N : ℝ} {p P : Z → ℝ}
    (D : Jet m → Z → ℝ × ℝ → ℝ) {t : Z} (hN : 0 < N) (hp : 0 < p t) (hP : 0 < P t) :
    0 ≤ jetNorm N p P D t :=
  Real.iSup_nonneg fun k => mul_nonneg (weight_pos hN hp hP k).le
    (Real.iSup_nonneg fun _ => abs_nonneg _)

/-- The passage back from the weighted maximum to a single derivative. -/
theorem derivative_le {m : ℕ} {Z : Type*} {N : ℝ} {p P : Z → ℝ}
    {D : Jet m → Z → ℝ × ℝ → ℝ} {t : Z} (k : Jet m) (x : ℝ × ℝ)
    (hN : 0 < N) (hp : 0 < p t) (hP : 0 < P t)
    (hb : BddAbove (range fun y => |D k t y|)) :
    |D k t x| ≤ jetNorm N p P D t / weight N (p t) (P t) k := by
  have h := weight_pos hN hp hP k
  rw [le_div_iff₀ h, mul_comm]
  refine (mul_le_mul_of_nonneg_left (le_ciSup hb x) h.le).trans ?_
  exact le_ciSup (f := fun j => weight N (p t) (P t) j * (⨆ y, |D j t y|))
    (finite_range _).bddAbove k

/-- A continuous backwards majorant on an arbitrary closed subinterval of
local existence, with its own threshold M. Integrability is enough for
continuity of the primitive. A first crossing forces a bound on all later
times because the source is nonnegative. -/
theorem backward_majorant {S T a M : ℝ} {F G : ℝ → ℝ} (hST : S ≤ T)
    (hF : IntervalIntegrable F volume S T) (hG : IntervalIntegrable G volume S T)
    (hF0 : ∀ t ∈ Icc S T, 0 ≤ F t) (hG0 : ∀ t ∈ Icc S T, 0 ≤ G t)
    (hsmall : a + (∫ t in S..T, G t) < M)
    (hadm : ∀ t ∈ Icc S T, a + (∫ s in t..T, F s) ≤ M → F t ≤ G t) :
    ∀ t ∈ Icc S T, a + (∫ s in t..T, F s) < M := by
  let B (t : ℝ) := a + (∫ s in t..T, F s)
  have hB : ContinuousOn B (Icc S T) := by
    have hfi : IntegrableOn F (uIcc S T) := by
      rw [uIcc_of_le hST]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hST).mp hF
    have hc := intervalIntegral.continuousOn_primitive_interval_left hfi
    rw [uIcc_of_le hST] at hc
    exact continuousOn_const.add hc
  have hmono : AntitoneOn B (Icc S T) := by
    intro t ht s hs hts
    refine add_le_add_right (intervalIntegral.integral_mono_interval (f := F) (μ := volume) hts hs.2 le_rfl ?_ ?_) _
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr <|
        Filter.Eventually.of_forall fun x hx => hF0 x ⟨ht.1.trans hx.1.le, hx.2⟩
    · apply hF.mono_set
      rw [uIcc_of_le hST, uIcc_of_le ht.2]
      exact Icc_subset_Icc ht.1 le_rfl
  have hBT : B T ≤ M := by
    have hn := intervalIntegral.integral_nonneg (μ := volume) hST hG0
    simpa [B] using (show a ≤ M by linarith)
  intro t ht
  change B t < M
  by_contra! hbad
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' ht.2
    (hB.mono (Icc_subset_Icc ht.1 le_rfl)) (show M ∈ Icc (B T) (B t) from ⟨hBT, hbad⟩)
  have hr' : r ∈ Icc S T := ⟨ht.1.trans hr.1, hr.2⟩
  have hsub : uIcc r T ⊆ uIcc S T := by
    rw [uIcc_of_le hr.2, uIcc_of_le hST]
    exact Icc_subset_Icc hr'.1 le_rfl
  have hcmp : (∫ s in r..T, F s) ≤ ∫ s in r..T, G s := by
    apply intervalIntegral.integral_mono_on hr.2 (hF.mono_set hsub) (hG.mono_set hsub)
    intro s hs
    have hs' : s ∈ Icc S T := ⟨hr'.1.trans hs.1, hs.2⟩
    exact hadm s hs' ((hmono hr' hs' hs.1).trans he.le)
  have hwhole := intervalIntegral.integral_mono_interval (f := G) (μ := volume) hr'.1 hr'.2 le_rfl
    ((ae_restrict_iff' measurableSet_Ioc).mpr <|
      Filter.Eventually.of_forall fun x hx => hG0 x ⟨hx.1.le, hx.2⟩) hG
  change a + (∫ s in r..T, F s) = M at he
  linarith only [he, hsmall, hcmp, hwhole]

/-- The nonlinear integrand is integrable on each compact
interval where the local solution has a (possibly very large) uniform bound. -/
theorem source_integrable {S T : ℝ} {u α₁ α₂ : ℝ → ℝ} (hST : S ≤ T)
    (h₁ : IntervalIntegrable α₁ volume S T) (h₂ : IntervalIntegrable α₂ volume S T)
    (hm : AEMeasurable u (volume.restrict (Icc S T)))
    (hb : ∃ C : ℝ, ∀ t ∈ Icc S T, ‖u t‖ ≤ C) :
    IntervalIntegrable (fun t => (α₁ t + α₂ t * u t) * u t) volume S T := by
  obtain ⟨C, hC⟩ := hb
  have hC' : ∀ᵐ t ∂volume.restrict (Icc S T), ‖u t‖ ≤ C :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hST] at h₁ h₂ ⊢
  exact (h₁.integrable.add (h₂.integrable.mul_bdd hm.aestronglyMeasurable hC')).mul_bdd
    hm.aestronglyMeasurable hC'

/-- Backwards quadratic bootstrap, with only measurability assumed for u.
The bound in hb is discarded. The constant a may be any upper bound
on the terminal norm plus the integrated inhomogeneous error. -/
theorem quadratic_bootstrap {S T a : ℝ} {u α₁ α₂ : ℝ → ℝ} (hST : S ≤ T)
    (ha : 0 < a) (h₁ : IntervalIntegrable α₁ volume S T)
    (h₂ : IntervalIntegrable α₂ volume S T)
    (h₁0 : ∀ t ∈ Icc S T, 0 ≤ α₁ t) (h₂0 : ∀ t ∈ Icc S T, 0 ≤ α₂ t)
    (hu : ∀ t ∈ Icc S T, 0 ≤ u t) (hm : AEMeasurable u (volume.restrict (Icc S T)))
    (hb : ∃ C : ℝ, ∀ t ∈ Icc S T, ‖u t‖ ≤ C)
    (hsmall : 2 * (∫ t in S..T, α₁ t) + 4 * a * (∫ t in S..T, α₂ t) < 1)
    (hest : ∀ t ∈ Icc S T, u t ≤ a + (∫ s in t..T, (α₁ s + α₂ s * u s) * u s)) :
    ∀ t ∈ Icc S T, u t < 2 * a := by
  let G := fun t => (α₁ t + α₂ t * (2 * a)) * (2 * a)
  have hG : IntervalIntegrable G volume S T := (h₁.add (h₂.mul_const _)).mul_const _
  have hbound : a + (∫ s in S..T, G s) < 2 * a := by
    unfold G
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add h₁ (h₂.mul_const _), intervalIntegral.integral_mul_const]
    linarith only [mul_lt_mul_of_pos_left hsmall ha]
  have hF := source_integrable hST h₁ h₂ hm hb
  have ha' : 0 < 2 * a := by positivity
  intro t ht
  refine (hest t ht).trans_lt (backward_majorant hST hF hG ?_ ?_ hbound ?_ t ht)
  · intro s hs
    exact mul_nonneg (add_nonneg (h₁0 s hs) (mul_nonneg (h₂0 s hs) (hu s hs))) (hu s hs)
  · intro s hs
    exact mul_nonneg (add_nonneg (h₁0 s hs) (mul_nonneg (h₂0 s hs) ha'.le)) ha'.le
  · intro s hs h
    have hle := (hest s hs).trans h
    exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hle (h₂0 s hs)) _)
      hle (hu s hs) (add_nonneg (h₁0 s hs) (mul_nonneg (h₂0 s hs) ha'.le))

/-- The strict bootstrap margin follows from Q ≥ 4,
∫α₁ ≤ Q⁻¹, ∫α₂ ≤ E and a E ≤ 1/16. -/
theorem scale_margin {S T Q E a : ℝ} {α₁ α₂ : ℝ → ℝ}
    (hQ : 4 ≤ Q) (ha : 0 ≤ a)
    (h₁ : (∫ t in S..T, α₁ t) ≤ Q⁻¹) (h₂ : (∫ t in S..T, α₂ t) ≤ E)
    (hE : a * E ≤ 1 / 16) :
    2 * (∫ t in S..T, α₁ t) + 4 * a * (∫ t in S..T, α₂ t) < 1 := by
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hQ
  rw [one_div] at hi
  linarith only [hi, h₁, mul_le_mul_of_nonneg_left h₂ ha, hE]

/-- Running maximum. For `st:early`, take f(s) = λ(s)/λ(T). -/
def peak (f : ℝ → ℝ) (T t : ℝ) := sSup (f '' Icc t T)

theorem peak_antitoneOn {f : ℝ → ℝ} {S T : ℝ} (hf : ContinuousOn f (Icc S T)) :
    AntitoneOn (peak f T) (Icc S T) := by
  intro t ht s hs hts
  have hft := hf.mono (Icc_subset_Icc ht.1 (le_refl T))
  have hsubset : Icc s T ⊆ Icc t T := Icc_subset_Icc hts le_rfl
  exact csSup_le ((nonempty_Icc.mpr hs.2).image f)
    fun _ hy => le_csSup (isCompact_Icc.bddAbove_image hft) (image_mono hsubset hy)

theorem le_peak {f : ℝ → ℝ} {S T t s : ℝ}
    (hf : ContinuousOn f (Icc S T)) (ht : S ≤ t) (hs : s ∈ Icc t T) :
    f s ≤ peak f T t :=
  le_csSup (isCompact_Icc.bddAbove_image (hf.mono (Icc_subset_Icc ht (le_refl T))))
    (mem_image_of_mem _ hs)

/-- The basic inequalities for p₁ and π used in the weight estimates. -/
theorem normalized_peak {L : ℝ → ℝ} {S T t : ℝ} (hL : ContinuousOn L (Icc S T))
    (hpos : ∀ s ∈ Icc S T, 0 < L s) (ht : t ∈ Icc S T) :
    let P := peak (fun s => L s / L T) T
    AntitoneOn P (Icc S T) ∧ 1 ≤ P t ∧ (L T / L t)⁻¹ ≤ P t := by
  have hT := hpos T (right_mem_Icc.mpr (ht.1.trans ht.2))
  have hf : ContinuousOn (fun s => L s / L T) (Icc S T) := hL.div_const _
  refine ⟨peak_antitoneOn hf, ?_, ?_⟩
  · simpa only [div_self hT.ne'] using le_peak hf ht.1 (right_mem_Icc.mpr ht.2)
  · rw [inv_div]
    exact le_peak hf ht.1 (left_mem_Icc.mpr ht.2)

/-- Constants in this rough estimate may depend on the whole interval of
local existence. They disappear from the sharp bound. -/
theorem jetNorm_bounded {m : ℕ} {S T N C : ℝ} {p P : ℝ → ℝ}
    {D : Jet m → ℝ → ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hp : ContinuousOn p (Icc S T)) (hp0 : ∀ t ∈ Icc S T, 0 < p t)
    (hP : ∀ t ∈ Icc S T, 1 ≤ P t)
    (hC : 0 ≤ C) (hb : ∀ k t, t ∈ Icc S T → ∀ x, |D k t x| ≤ C) :
    ∃ B : ℝ, ∀ t ∈ Icc S T, ‖jetNorm N p P D t‖ ≤ B := by
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hp
  have hM : 1 ≤ max 1 A := le_max_left _ _
  refine ⟨(max 1 A) ^ m * C, ?_⟩
  intro t ht
  have hpM : p t ≤ max 1 A :=
    (hA (mem_image_of_mem p ht)).trans (le_max_right _ _)
  have hN0 := zero_lt_one.trans_le hN
  have hP0 := zero_lt_one.trans_le (hP t ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (jetNorm_nonneg D hN0 (hp0 t ht) hP0)]
  refine Real.iSup_le (fun k => ?_) (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) hC)
  have hw : weight N (p t) (P t) k ≤ (max 1 A) ^ m := by
    have hpow : (p t) ^ k.val.1.val ≤ (max 1 A) ^ m :=
      (pow_le_pow_left₀ (hp0 t ht).le hpM _).trans
        (pow_le_pow_right₀ hM ((Nat.le_add_right _ _).trans k.property))
    have hinv : ((N * P t) ^ k.val.2.val)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hN (hP t ht)))
    exact (mul_le_of_le_one_left (pow_nonneg (hp0 t ht).le _) hinv).trans hpow
  exact mul_le_mul hw (ciSup_le (hb k t ht)) (Real.iSup_nonneg fun _ => abs_nonneg _)
    (pow_nonneg (zero_le_one.trans hM) _)

/-- On a closed time interval the running maximum need only be antitone.
There is no assumption on the extensions of the data outside that interval. -/
theorem aemeasurable_jetNorm {m : ℕ} {S T N : ℝ} {p P : ℝ → ℝ}
    {D : Jet m → ℝ → ℝ × ℝ → ℝ}
    (hp : ContinuousOn p (Icc S T)) (hP : AntitoneOn P (Icc S T))
    (ht : ∀ k x, Measurable fun t : Icc S T => D k t x)
    (hx : ∀ k t, t ∈ Icc S T → Continuous (D k t))
    (hb : ∀ k t, t ∈ Icc S T → BddAbove (range fun x => |D k t x|)) :
    AEMeasurable (jetNorm N p P D) (volume.restrict (Icc S T)) := by
  have hP' : Antitone (fun t : Icc S T => P t) :=
    fun s t hst => hP s.property t.property hst
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
  exact measurable_jetNorm (N := N) (p := fun t : Icc S T => p t)
    (P := fun t : Icc S T => P t) (D := fun k (t : Icc S T) => D k t)
    hp.domRestrict.measurable hP'.measurable ht (fun k t => hx k t t.property)
    (fun k t => hb k t t.property)

/-- This converts the weighted norm to any derivative of order at most m,
using only the pointwise inequality p₁⁻¹ ≤ π. -/
theorem inv_weight_le {m : ℕ} {N p P : ℝ} (hN : 1 ≤ N) (hp : 0 < p)
    (hP : 1 ≤ P) (hi : p⁻¹ ≤ P) (k : Jet m) :
    (weight N p P k)⁻¹ ≤ (N * P) ^ m := by
  have hone := one_le_mul_of_one_le_of_one_le hN hP
  have hle := hi.trans (le_mul_of_one_le_left (zero_le_one.trans hP) hN)
  unfold weight
  rw [mul_inv, inv_inv, ← inv_pow, mul_comm (_ ^ k.val.2.val)]
  calc
    _ ≤ (N * P) ^ k.val.1.val * (N * P) ^ k.val.2.val :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hle _)
        (pow_nonneg (zero_le_one.trans hone) _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hone k.property

/-- Bootstrap bound for `st:early`. D represents the derivatives of
W − W_b on [S,T], where T is the joining time. The only input involving the
transport equation is the weighted integral inequality (hest). The hypotheses
on C hold on any compact subinterval of a bounded local solution. -/
theorem early_estimate {m : ℕ} {S T N C Q E a : ℝ} {p P α₁ α₂ : ℝ → ℝ}
    {D : Jet m → ℝ → ℝ × ℝ → ℝ}
    (hST : S ≤ T) (hN : 1 ≤ N) (hp : ContinuousOn p (Icc S T))
    (hp0 : ∀ t ∈ Icc S T, 0 < p t) (hP : ∀ t ∈ Icc S T, 1 ≤ P t)
    (hi : ∀ t ∈ Icc S T, (p t)⁻¹ ≤ P t) (hPanti : AntitoneOn P (Icc S T))
    (ht : ∀ k x, Measurable fun t : Icc S T => D k t x)
    (hx : ∀ k t, t ∈ Icc S T → Continuous (D k t))
    (hC : 0 ≤ C) (hb : ∀ k t, t ∈ Icc S T → ∀ x, |D k t x| ≤ C)
    (hQ : 4 ≤ Q) (ha : 0 < a) (hE : a * E ≤ 1 / 16)
    (h₁ : IntervalIntegrable α₁ volume S T) (h₂ : IntervalIntegrable α₂ volume S T)
    (h₁0 : ∀ t ∈ Icc S T, 0 ≤ α₁ t) (h₂0 : ∀ t ∈ Icc S T, 0 ≤ α₂ t)
    (h₁s : (∫ t in S..T, α₁ t) ≤ Q⁻¹) (h₂s : (∫ t in S..T, α₂ t) ≤ E)
    (hest : ∀ t ∈ Icc S T, jetNorm N p P D t ≤
      a + (∫ s in t..T, (α₁ s + α₂ s * jetNorm N p P D s) * jetNorm N p P D s)) :
    ∀ t ∈ Icc S T, jetNorm N p P D t < 2 * a ∧
      ∀ k x, |D k t x| ≤ 2 * a * (N * P t) ^ m := by
  have hb' : ∀ k t, t ∈ Icc S T → BddAbove (range fun x => |D k t x|) := by
    intro k t h
    exact ⟨C, forall_mem_range.mpr (hb k t h)⟩
  have hM := aemeasurable_jetNorm (N := N) hp hPanti ht hx hb'
  have hB := jetNorm_bounded hN hp hp0 hP hC hb
  have hN0 := zero_lt_one.trans_le hN
  have hP0 (t) (h : t ∈ Icc S T) := zero_lt_one.trans_le (hP t h)
  have hnn (t) (h : t ∈ Icc S T) := jetNorm_nonneg D hN0 (hp0 t h) (hP0 t h)
  have hboot := quadratic_bootstrap hST ha h₁ h₂ h₁0 h₂0 hnn hM hB
    (scale_margin hQ ha.le h₁s h₂s hE) hest
  intro t h
  refine ⟨hboot t h, ?_⟩
  intro k x
  refine (derivative_le k x hN0 (hp0 t h) (hP0 t h) (hb' k t h)).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul (hboot t h).le (inv_weight_le hN (hp0 t h) (hP t h) (hi t h) k)
    (inv_nonneg.mpr (weight_pos hN0 (hp0 t h) (hP0 t h) k).le) (by positivity)

/-- In the backwards integral along one characteristic the weight at the
starting time can be moved to later times because it is nondecreasing. -/
theorem characteristic_bound {t T A B : ℝ} {r w g : ℝ → ℝ} (ht : t ≤ T)
    (hw : MonotoneOn w (Icc t T)) (hw0 : 0 ≤ w t)
    (hr : IntervalIntegrable r volume t T) (hg : IntervalIntegrable g volume t T)
    (he : A = B - ∫ s in t..T, r s)
    (hb : ∀ s ∈ Icc t T, w s * |r s| ≤ g s) :
    w t * |A| ≤ w T * |B| + ∫ s in t..T, g s := by
  have ht' := left_mem_Icc.mpr ht
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hw0).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (hw ht' (right_mem_Icc.mpr ht) ht) (abs_nonneg _)) ?_
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs ht) hw0).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht (hr.abs.const_mul _) hg
  intro s hs
  exact (mul_le_mul_of_nonneg_right (hw ht' hs hs.1) (abs_nonneg _)).trans (hb s hs)

/-- The characteristic identity for a mixed derivative. Its right side is
the commutator R evaluated along the characteristic. -/
def TransportedJet {m : ℕ} (p : ℝ → ℝ) (D R : Jet m → ℝ → ℝ × ℝ → ℝ)
    (S T : ℝ) : Prop :=
  ∀ k t, t ∈ Icc S T → ∀ x : ℝ × ℝ, ∃ γ : ℝ → ℝ × ℝ, γ t = x ∧
    IntervalIntegrable (fun s => R k s (γ s)) volume t T ∧
    p t ^ k.val.1.val * D k t x =
      p T ^ k.val.1.val * D k T (γ T) - ∫ s in t..T, R k s (γ s)

/-- The same integrable majorant works for all points and all
mixed derivatives, and the outer maximum is over finitely many indices. -/
theorem transport_estimate {m : ℕ} {S T N : ℝ} {p P g : ℝ → ℝ}
    {D R : Jet m → ℝ → ℝ × ℝ → ℝ}
    (hN : 0 < N) (hp : ∀ t ∈ Icc S T, 0 < p t)
    (hP : ∀ t ∈ Icc S T, 0 < P t) (hanti : AntitoneOn P (Icc S T))
    (hD : ∀ k, BddAbove (range fun x => |D k T x|))
    (htransport : TransportedJet p D R S T)
    (hg : IntervalIntegrable g volume S T)
    (hR : ∀ k s, s ∈ Icc S T → ∀ y,
      ((N * P s) ^ k.val.2.val)⁻¹ * |R k s y| ≤ g s) :
    ∀ t ∈ Icc S T, jetNorm N p P D t ≤ jetNorm N p P D T + ∫ s in t..T, g s := by
  intro t ht
  have hT := right_mem_Icc.mpr (ht.1.trans ht.2)
  have hsub : Icc t T ⊆ Icc S T := Icc_subset_Icc ht.1 le_rfl
  have hg' : IntervalIntegrable g volume t T := by
    apply hg.mono_set
    rw [uIcc_of_le ht.2, uIcc_of_le (ht.1.trans ht.2)]
    exact hsub
  have : Nonempty (Jet m) := ⟨⟨(0, 0), by simp⟩⟩
  refine ciSup_le fun k => ?_
  have hw := weight_pos hN (hp t ht) (hP t ht) k
  apply (le_div_iff₀' hw).mp
  refine ciSup_le fun x => (le_div_iff₀' hw).mpr ?_
  obtain ⟨γ, _, hr, he⟩ := htransport k t ht x
  let w (s : ℝ) := ((N * P s) ^ k.val.2.val)⁻¹
  have hmono : MonotoneOn w (Icc t T) := by
    intro u hu v hv huv
    have hv' := mul_pos hN (hP v (hsub hv))
    apply inv_anti₀ (pow_pos hv' _)
    exact pow_le_pow_left₀ hv'.le
      (mul_le_mul_of_nonneg_left (hanti (hsub hu) (hsub hv) huv) hN.le) _
  have hw0 : 0 ≤ w t := inv_nonneg.mpr (pow_nonneg (mul_pos hN (hP t ht)).le _)
  have hc := characteristic_bound ht.2 hmono hw0 hr hg' he
    (fun s hs => hR k s (hsub hs) (γ s))
  rw [abs_mul, abs_of_pos (pow_pos (hp t ht) _), abs_mul, abs_of_pos (pow_pos (hp T hT) _),
    ← mul_assoc, ← mul_assoc] at hc
  refine hc.trans (add_le_add_left ?_ _)
  exact (le_div_iff₀' (weight_pos hN (hp T hT) (hP T hT) k)).mp
    (derivative_le k (γ T) hN (hp T hT) (hP T hT) (hD k))

/-- The weighted estimate starting from the commutator identities along
characteristics. Here δ bounds the inhomogeneous term from V₁. Its full
integral is charged just once, to the terminal constant a. -/
theorem early_estimate_of_transport {m : ℕ} {S T N C Q E a : ℝ}
    {p P α₁ α₂ δ : ℝ → ℝ} {D R : Jet m → ℝ → ℝ × ℝ → ℝ}
    (hST : S ≤ T) (hN : 1 ≤ N) (hp : ContinuousOn p (Icc S T))
    (hp0 : ∀ t ∈ Icc S T, 0 < p t) (hP : ∀ t ∈ Icc S T, 1 ≤ P t)
    (hi : ∀ t ∈ Icc S T, (p t)⁻¹ ≤ P t) (hPanti : AntitoneOn P (Icc S T))
    (ht : ∀ k x, Measurable fun t : Icc S T => D k t x)
    (hx : ∀ k t, t ∈ Icc S T → Continuous (D k t))
    (hC : 0 ≤ C) (hb : ∀ k t, t ∈ Icc S T → ∀ x, |D k t x| ≤ C)
    (hQ : 4 ≤ Q) (ha : 0 < a) (hE : a * E ≤ 1 / 16)
    (h₁ : IntervalIntegrable α₁ volume S T) (h₂ : IntervalIntegrable α₂ volume S T)
    (h₁0 : ∀ t ∈ Icc S T, 0 ≤ α₁ t) (h₂0 : ∀ t ∈ Icc S T, 0 ≤ α₂ t)
    (h₁s : (∫ t in S..T, α₁ t) ≤ Q⁻¹) (h₂s : (∫ t in S..T, α₂ t) ≤ E)
    (hδ : IntervalIntegrable δ volume S T) (hδ0 : ∀ t ∈ Icc S T, 0 ≤ δ t)
    (hterminal : jetNorm N p P D T + (∫ s in S..T, δ s) ≤ a)
    (htransport : TransportedJet p D R S T)
    (hR : ∀ k s, s ∈ Icc S T → ∀ y, ((N * P s) ^ k.val.2.val)⁻¹ * |R k s y| ≤
      δ s + (α₁ s + α₂ s * jetNorm N p P D s) * jetNorm N p P D s) :
    ∀ t ∈ Icc S T, jetNorm N p P D t < 2 * a ∧
      ∀ k x, |D k t x| ≤ 2 * a * (N * P t) ^ m := by
  refine early_estimate hST hN hp hp0 hP hi hPanti ht hx hC hb hQ ha hE
    h₁ h₂ h₁0 h₂0 h₁s h₂s ?_
  have hb' : ∀ k t, t ∈ Icc S T → BddAbove (range fun x => |D k t x|) := by
    intro k t h
    exact ⟨C, forall_mem_range.mpr (hb k t h)⟩
  have hF := source_integrable hST h₁ h₂
    (aemeasurable_jetNorm (N := N) hp hPanti ht hx hb') (jetNorm_bounded hN hp hp0 hP hC hb)
  have hP0 (t) (h : t ∈ Icc S T) := zero_lt_one.trans_le (hP t h)
  intro t h
  refine (transport_estimate (zero_lt_one.trans_le hN) hp0 hP0 hPanti
    (fun k => hb' k T (right_mem_Icc.mpr hST)) htransport (hδ.add hF) hR t h).trans ?_
  have hsub : uIcc t T ⊆ uIcc S T := by
    rw [uIcc_of_le h.2, uIcc_of_le hST]
    exact Icc_subset_Icc h.1 le_rfl
  rw [intervalIntegral.integral_add (hδ.mono_set hsub) (hF.mono_set hsub), ← add_assoc]
  have hδ' := intervalIntegral.integral_mono_interval (f := δ) (μ := volume) h.1 h.2 le_rfl
    ((ae_restrict_iff' measurableSet_Ioc).mpr <|
      Filter.Eventually.of_forall fun x hx => hδ0 x ⟨hx.1.le, hx.2⟩) hδ
  exact add_le_add_left ((add_le_add_right hδ' _).trans hterminal) _

/-- The weight on the differentiated background.
Use i = i₀ − i′, j = j₀ − j′, H = l². -/
theorem source_weight {N P p H : ℝ} {i m : ℕ} (j : ℕ)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hp : 0 < p)
    (hH : 1 ≤ H) (hpH : p * P ≤ H) (hi : i ≤ m) :
    ((N * P)^j)⁻¹ * p^i ≤ H^m := by
  have hp' := (le_mul_of_one_le_right hp.le hP).trans hpH
  have hinv := inv_le_one_of_one_le₀
    (one_le_pow₀ (n := j) (one_le_mul_of_one_le_of_one_le hN hP))
  exact (mul_le_of_le_one_left (pow_nonneg hp.le i) hinv).trans <|
    (pow_le_pow_left₀ hp.le hp' i).trans (pow_le_pow_right₀ hH hi)

/-- Both linear commutator weights of `st:cw`.
Writing them using division or multiplication avoids negative natural
exponents. The disjunction i′ > 0 or j′ > 0 is essential. -/
theorem commutator_weights {N P p H : ℝ} {i j m : ℕ}
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hp : 0 < p) (hpi : p⁻¹ ≤ P)
    (hH : 1 ≤ H) (hpH : p * P ≤ H) (hpos : 0 < i + j) (hm : i + j ≤ m) :
    let w := ((N * P)^j)⁻¹ * p^i
    w / p ≤ H^m ∧ w * (N * P) ≤ N * H^m := by
  have hi := (Nat.le_add_right i j).trans hm
  have hNP := one_le_mul_of_one_le_of_one_le hN hP
  have hNP0 := zero_lt_one.trans_le hNP
  have hinv := hpi.trans (le_mul_of_one_le_left (zero_le_one.trans hP) hN)
  have hN0 := zero_le_one.trans hN
  have hH0 := zero_le_one.trans hH
  have hp' := (le_mul_of_one_le_right hp.le hP).trans hpH
  dsimp only
  cases j with
  | zero =>
    cases i with
    | zero => exact False.elim ((lt_irrefl 0) hpos)
    | succ n =>
      simp only [pow_zero, inv_one, one_mul, pow_succ, mul_div_cancel_right₀ _ hp.ne']
      have hn := (Nat.le_succ n).trans hi
      have hl := (pow_le_pow_left₀ hp.le hp' n).trans (pow_le_pow_right₀ hH hn)
      refine ⟨hl, ?_⟩
      calc
        p ^ n * p * (N * P) = N * (p ^ n * (p * P)) := by ring
        _ ≤ N * (H ^ n * H) := mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hp.le hp' n) hpH
            (mul_pos hp (zero_lt_one.trans_le hP)).le (pow_nonneg hH0 _)) hN0
        _ ≤ N * H ^ m := by
          rw [← pow_succ]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hi) hN0
  | succ n =>
    have he : ((N * P) ^ (n + 1))⁻¹ * p ^ i * (N * P) ≤ H ^ m := by
      rw [pow_succ, mul_inv, mul_right_comm, mul_assoc _ _ (N * P), inv_mul_cancel₀ hNP0.ne', mul_one]
      exact source_weight n hN hP hp hH hpH hi
    constructor
    · rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hNP0.le _)) (pow_nonneg hp.le _))).trans he
    · exact he.trans (le_mul_of_one_le_left (pow_nonneg hH0 _) hN)

end Gsqg.EarlyBootstrap
