module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Absolute convergence before the nonlinear Fourier inversion

Section 3, Lemma 3.6 (`nl:mult`) and (3.19)–(3.20) (`nl:Dn`, `nl:Dnx`).
Use the coordinates `z = (r, v)` with `v = y - y'`. Since the support of the
coefficient confines both `y` and `y'` to the two profile intervals, it
suffices to integrate over `|v| ≤ 3`. The plane norm below is the maximum
norm. This makes the dominating function larger than for Euclidean distance.
The frequency measure is arbitrary σ-finite, so integer atoms are retained.
-/

noncomputable section

open MeasureTheory Set Filter Function

namespace Gsqg.Multilinear

/-- The physical integration measure on `ℝ × [-3,3]`. -/
abbrev strip : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Icc (-3 : ℝ) 3))

/-- The remaining singularity after using two sup bounds and `n - 2`
Lipschitz bounds in the proof of Lemma 3.6. -/
def majorant (α : ℝ) (z : ℝ × ℝ) : ℝ := ‖z‖ ^ (-(1 + α))

lemma majorant_nonneg (α : ℝ) (z : ℝ × ℝ) : 0 ≤ majorant α z :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- The physical majorant is integrable on the whole unbounded strip.
The two endpoints of the range of `α` enter different parts of the proof. -/
theorem majorant_integrable {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    Integrable (majorant α) strip := by
  have hm : Measurable (majorant α) := by unfold majorant; fun_prop
  have hnear : IntegrableOn (majorant α) (Metric.ball 0 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine integrableOn_ball_of_norm_le_rpow (α := 1 + α) (C := 1) ?_ ?_ ?_ ?_
    · simp [Module.finrank_prod]
    · simpa [Module.finrank_prod] using show 1 + α < 2 by linarith
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (majorant_nonneg α z), one_mul]; exact le_rfl
    · exact hm.aestronglyMeasurable
  have hstrip : strip ≤ ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [Measure.restrict_univ, strip] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) univ (Icc (-3 : ℝ) 3)).trans_le
        Measure.restrict_le_self
  have hfar : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(1 + α))) volume :=
    integrable_one_add_norm (by simpa using h₀)
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc (-3 : ℝ) 3)) :=
    integrable_const _
  have hn := (hnear.integrable_indicator measurableSet_ball).mono_measure hstrip
  have ht := (hfar.const_mul ((2:ℝ)⁻¹ ^ (-(1 + α)))).mul_prod hone
  refine (hn.add ht).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (majorant_nonneg α z), mul_one]
  by_cases hz : z ∈ Metric.ball (0 : ℝ × ℝ) 1
  · rw [indicator_of_mem hz]
    exact le_add_of_nonneg_right (by positivity)
  · rw [indicator_of_notMem hz, zero_add, ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have hu : 1 ≤ ‖z‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hz)
    have hf : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    linarith

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} [SigmaFinite μ]

/-- Independent frequencies in (3.19). -/
abbrev frequencies (ι : Type*) [Fintype ι] (μ : Measure ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => μ

/-- Integrability and the exact mass of the full absolute majorant.
The same argument applies for each summand of a differentiated formula,
with its own choice of two free indices. -/
theorem product_majorant {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1)
    (C : ℝ) {w : ι → ℝ → ℝ} (hw : ∀ i, Integrable (w i) μ) :
    let g := fun p : (ι → ℝ) × (ℝ × ℝ) =>
      (∏ i, w i (p.1 i)) * (C * majorant α p.2)
    Integrable g ((frequencies ι μ).prod strip) ∧
    (∫ p, g p ∂(frequencies ι μ).prod strip) =
      (∏ i, ∫ k, w i k ∂μ) * (C * ∫ z, majorant α z ∂strip) := by
  let u := fun k : ι → ℝ => ∏ i, w i (k i)
  have hu : Integrable u (frequencies ι μ) := Integrable.fintype_prod hw
  refine ⟨hu.mul_prod ((majorant_integrable h₀ h₁).const_mul C), ?_⟩
  dsimp only
  rw [integral_prod_mul (μ := frequencies ι μ) (ν := strip) u (fun z => C * majorant α z)]
  rw [integral_const_mul, show (∫ k, u k ∂frequencies ι μ) = ∏ i, ∫ k, w i k ∂μ from
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := fun _ => μ) w]

/-- Quantitative Fubini under the single-frequency bounds of Lemma 3.6.
Both iterated integrals are absolutely convergent, with integrable sections
in each direction almost everywhere. -/
theorem fubini {α C : ℝ} (h₀ : 0 < α) (h₁ : α < 1)
    {w : ι → ℝ → ℝ} (hw : ∀ i, Integrable (w i) μ)
    {F : (ι → ℝ) → (ℝ × ℝ) → ℂ}
    (hm : AEStronglyMeasurable (uncurry F) ((frequencies ι μ).prod strip))
    (hF : ∀ᵐ p ∂(frequencies ι μ).prod strip,
      ‖F p.1 p.2‖ ≤ (∏ i, w i (p.1 i)) * (C * majorant α p.2)) :
    Integrable (uncurry F) ((frequencies ι μ).prod strip) ∧
    (∫ p, ‖F p.1 p.2‖ ∂(frequencies ι μ).prod strip) ≤
      (∏ i, ∫ k, w i k ∂μ) * (C * ∫ z, majorant α z ∂strip) ∧
    (∫ k, ∫ z, F k z ∂strip ∂frequencies ι μ) =
      ∫ z, ∫ k, F k z ∂frequencies ι μ ∂strip := by
  obtain ⟨hg, hval⟩ := product_majorant h₀ h₁ C hw
  have h := hg.mono' hm hF
  exact ⟨h, (integral_mono_ae h.norm hg hF).trans_eq hval, integral_integral_swap h⟩


/-- A Fourier character of a real phase. -/
def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

@[simp]
lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, mul_add, Complex.exp_add]

lemma phase_displacement (s t : ℝ) : ‖phase (s + t) - phase s‖ ≤ |t| := by
  rw [phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- One frequency factor, including the corresponding part of the phase
in (3.19). Its inverse transform is a physical-space difference. -/
def delta (lambda x y : ℝ) (a : ℝ → ℝ → ℂ) (k : ℝ) (z : ℝ × ℝ) : ℂ :=
  phase (k * x) * a k y - phase (k * (x - lambda * z.1)) * a k (y - z.2)

theorem delta_factored (lambda x y : ℝ) (a : ℝ → ℝ → ℂ) (k : ℝ) (z : ℝ × ℝ) :
    delta lambda x y a k z =
      phase (k * x) * (a k y - phase (-(lambda * k * z.1)) * a k (y - z.2)) := by
  rw [delta, show k * (x - lambda * z.1) = k * x + -(lambda * k * z.1) by ring,
    phase_add, mul_sub, mul_assoc]

/-- The two free factors in `nl:Delta` only require a uniform bound. -/
theorem delta_free {lambda x y k B : ℝ} {a : ℝ → ℝ → ℂ} {z : ℝ × ℝ}
    (ha : ‖a k y‖ ≤ B) (hb : ‖a k (y - z.2)‖ ≤ B) :
    ‖delta lambda x y a k z‖ ≤ 2 * B := by
  unfold delta
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_mul, norm_phase, norm_phase, one_mul, one_mul]
  linarith

/-- The remaining factors in `nl:Delta`. The difference bound permits
arguments on opposite components of the profile support. -/
theorem delta_lipschitz {lambda x y k B : ℝ} {a : ℝ → ℝ → ℂ} {z : ℝ × ℝ}
    (hl : 0 ≤ lambda) (hb : ‖a k (y - z.2)‖ ≤ B)
    (hd : ‖a k y - a k (y - z.2)‖ ≤ 2 * |z.2| * B) :
    ‖delta lambda x y a k z‖ ≤ 2 * ((1 + lambda * |k|) * B) * ‖z‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  have hfst : |z.1| ≤ ‖z‖ := by simpa using norm_fst_le z
  have hsnd : |z.2| ≤ ‖z‖ := by simpa using norm_snd_le z
  have hph : ‖phase (k * x) - phase (k * (x - lambda * z.1))‖ ≤ lambda * |k| * ‖z‖ := by
    rw [norm_sub_rev, show k * (x - lambda * z.1) = k * x + -(lambda * k * z.1) by ring]
    refine (phase_displacement ..).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left hfst (by positivity)
  have hid : delta lambda x y a k z =
      phase (k * x) * (a k y - a k (y - z.2)) +
      (phase (k * x) - phase (k * (x - lambda * z.1))) * a k (y - z.2) := by
    unfold delta
    ring
  rw [hid]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, norm_phase, one_mul]
  calc
    _ ≤ 2 * ‖z‖ * B + lambda * |k| * ‖z‖ * B := by
      exact add_le_add (hd.trans (by gcongr)) (mul_le_mul hph hb (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      linarith [show 0 ≤ lambda * |k| * ‖z‖ * B by positivity]

variable [DecidableEq ι]

/-- On the `n-2` indices in `s`, pay the weighted C¹ bound. On the two
remaining indices, pay just the C⁰ bound. -/
def weight (s : Finset ι) (lambda : ℝ) (B : ι → ℝ → ℝ) (i : ι) (k : ℝ) : ℝ :=
  if i ∈ s then (1 + lambda * |k|) * B i k else B i k

omit [Fintype ι] [SigmaFinite μ] in
theorem weight_integrable {s : Finset ι} {lambda : ℝ} {B : ι → ℝ → ℝ}
    (hfree : ∀ i ∉ s, Integrable (B i) μ)
    (hrest : ∀ i ∈ s, Integrable (fun k => (1 + lambda * |k|) * B i k) μ) :
    ∀ i, Integrable (weight s lambda B i) μ := by
  intro i
  unfold weight
  by_cases hi : i ∈ s
  · simpa [hi] using hrest i hi
  · simpa [hi] using hfree i hi

/-- Multiply the two kinds of estimates without dividing by a frequency
norm, which might vanish. -/
theorem delta_product {lambda x y : ℝ} {z : ℝ × ℝ} {s : Finset ι}
    {a : ι → ℝ → ℝ → ℂ} {k : ι → ℝ} {B : ι → ℝ → ℝ}
    (hl : 0 ≤ lambda) (ha : ∀ i, ‖a i (k i) y‖ ≤ B i (k i))
    (hb : ∀ i, ‖a i (k i) (y - z.2)‖ ≤ B i (k i))
    (hd : ∀ i ∈ s, ‖a i (k i) y - a i (k i) (y - z.2)‖ ≤ 2 * |z.2| * B i (k i)) :
    ‖∏ i, delta lambda x y (a i) (k i) z‖ ≤
      (2 : ℝ) ^ Fintype.card ι * (∏ i, weight s lambda B i (k i)) * ‖z‖ ^ s.card := by
  rw [norm_prod]
  calc
    _ ≤ ∏ i, (2 * weight s lambda B i (k i) * (if i ∈ s then ‖z‖ else 1)) := by
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
      by_cases hi : i ∈ s
      · simp only [weight, ite_eq_left hi]
        exact delta_lipschitz hl (hb i) (hd i hi)
      · simp only [weight, ite_eq_right hi, mul_one]
        exact delta_free (ha i) (hb i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter]
      simp

variable {s : Finset ι} {lambda y α C : ℝ} {E : Set ℝ}
    {a : ι → ℝ → ℝ → ℂ} {B : ι → ℝ → ℝ} {K : ℝ × ℝ → ℂ}

/-- Assumptions at a fixed height `y`. Representatives of the input
coefficients are measurable, with bounds on the profile `E`; values off
the profile never enter the estimate. `B` is the C⁰ bound on the two free
indices, the C¹ bound on the others. -/
structure Inputs (μ : Measure ℝ) (s : Finset ι) (lambda y : ℝ) (E : Set ℝ)
    (a : ι → ℝ → ℝ → ℂ) (B : ι → ℝ → ℝ) : Prop where
  two_free : s.card + 2 = Fintype.card ι
  scale : 0 ≤ lambda
  height : y ∈ E
  measurable : ∀ i, Measurable (uncurry (a i))
  bound : ∀ i k, ∀ u ∈ E, ‖a i k u‖ ≤ B i k
  lipschitz : ∀ i ∈ s, ∀ k, ∀ u ∈ E, ‖a i k y - a i k u‖ ≤ 2 * |y-u| * B i k
  free : ∀ i ∉ s, Integrable (B i) μ
  weighted : ∀ i ∈ s, Integrable (fun k => (1 + lambda * |k|) * B i k) μ

/-- The normalized kernel here includes the coefficient `-q(y-v)/n!`.
The bound is the one supplied by Lemma 3.3(a),(c) after division by `n!`.
The value zero can be assigned at the single point `z = 0`. -/
structure KernelBound (n : ℕ) (α C y : ℝ) (E : Set ℝ) (K : ℝ × ℝ → ℂ) : Prop where
  nonneg : 0 ≤ C
  measurable : Measurable K
  support : ∀ z, K z ≠ 0 → y - z.2 ∈ E
  bound : ∀ z, ‖K z‖ ≤ C * 4^n * ‖z‖ ^ (-α - (n : ℝ) + 1)

/-- The full integrand of the iterated integral in (3.19). -/
def integrand (K : ℝ × ℝ → ℂ) (lambda x y : ℝ)
    (a : ι → ℝ → ℝ → ℂ) (k : ι → ℝ) (z : ℝ × ℝ) : ℂ :=
  K z * ∏ i, delta lambda x y (a i) (k i) z

omit [DecidableEq ι] in
theorem integrand_measurable (lambda x y : ℝ)
    (hK : Measurable K) (ha : ∀ i, Measurable (uncurry (a i))) :
    Measurable (uncurry (integrand K lambda x y a)) := by
  apply (hK.comp measurable_snd).mul
  apply Finset.measurable_prod
  intro i _
  have h₁ : Measurable (fun p : (ι → ℝ) × (ℝ × ℝ) => a i (p.1 i) y) :=
    (ha i).comp (f := fun p : (ι → ℝ) × (ℝ × ℝ) => (p.1 i, y)) (by fun_prop)
  have h₂ : Measurable (fun p : (ι → ℝ) × (ℝ × ℝ) => a i (p.1 i) (y - p.2.2)) :=
    (ha i).comp (f := fun p : (ι → ℝ) × (ℝ × ℝ) => (p.1 i, y-p.2.2)) (by fun_prop)
  have hu : Measurable (fun p : (ι → ℝ) × (ℝ × ℝ) => phase (p.1 i * x)) := by
    unfold phase; fun_prop
  have hv : Measurable (fun p : (ι → ℝ) × (ℝ × ℝ) => phase (p.1 i * (x - lambda * p.2.1))) := by
    unfold phase; fun_prop
  exact (hu.mul h₁).sub (hv.mul h₂)

omit [Fintype ι] [DecidableEq ι] [SigmaFinite μ] in
lemma cancel_powers {n m : ℕ} (hn : m + 2 = n) (h₀ : 0 < α) (z : ℝ × ℝ) :
    ‖z‖ ^ (-α - (n : ℝ) + 1) * ‖z‖ ^ m = majorant α z := by
  subst n
  unfold majorant
  by_cases hz : z = 0
  · subst z
    have h : -α - ((m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [norm_zero, Real.zero_rpow h, zero_mul, Real.zero_rpow (by linarith : -(1+α) ≠ 0)]
  · rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]
    congr 1
    push_cast
    ring

omit [SigmaFinite μ] in
theorem integrand_bound (x : ℝ) (h₀ : 0 < α) (ha : Inputs μ s lambda y E a B)
    (hK : KernelBound (Fintype.card ι) α C y E K) (k : ι → ℝ) (z : ℝ × ℝ) :
    ‖integrand K lambda x y a k z‖ ≤
      (∏ i, weight s lambda B i (k i)) * (C * 8 ^ Fintype.card ι * majorant α z) := by
  have hw : 0 ≤ ∏ i, weight s lambda B i (k i) := by
    apply Finset.prod_nonneg
    intro i _
    have hi := (norm_nonneg _).trans (ha.bound i (k i) y ha.height)
    have hl := ha.scale
    unfold weight
    split <;> positivity
  have hC := hK.nonneg
  rw [integrand, norm_mul]
  by_cases h : K z = 0
  · rw [h, norm_zero, zero_mul]
    exact mul_nonneg hw (mul_nonneg (by positivity) (majorant_nonneg ..))
  have hu := hK.support z h
  have hd : ∀ i ∈ s, ‖a i (k i) y - a i (k i) (y - z.2)‖ ≤ 2 * |z.2| * B i (k i) := by
    intro i hi
    simpa using ha.lipschitz i hi (k i) _ hu
  have hprod := delta_product (x := x) ha.scale
    (fun i => ha.bound i (k i) _ ha.height) (fun i => ha.bound i (k i) _ hu) hd
  refine (mul_le_mul (hK.bound z) hprod (norm_nonneg _) ((norm_nonneg _).trans (hK.bound z))).trans_eq ?_
  rw [← cancel_powers ha.two_free h₀ z, show (8:ℝ) = 4 * 2 by norm_num, mul_pow]
  ring

/-- Absolute convergence and the quantitative bound before interchanging
the two integrals. Neither an integral of a norm nor an integral of a
Fourier mode is presumed finite here. -/
theorem integrand_integrable (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (ha : Inputs μ s lambda y E a B) (hK : KernelBound (Fintype.card ι) α C y E K) :
    Integrable (uncurry (integrand K lambda x y a)) ((frequencies ι μ).prod strip) ∧
    (∫ p, ‖integrand K lambda x y a p.1 p.2‖ ∂(frequencies ι μ).prod strip) ≤
      (∏ i, ∫ k, weight s lambda B i k ∂μ) *
        (C * 8 ^ Fintype.card ι * ∫ z, majorant α z ∂strip) := by
  obtain ⟨hi,hb,_⟩ := fubini h₀ h₁ (weight_integrable ha.free ha.weighted)
    (integrand_measurable lambda x y hK.measurable ha.measurable).aestronglyMeasurable
    (Eventually.of_forall fun p => integrand_bound x h₀ ha hK p.1 p.2)
  exact ⟨hi,hb⟩

/-- `M_n` in `nl:M`, in the variable `v=y-y'`. -/
def mode (K : ℝ × ℝ → ℂ) (lambda y : ℝ) (a : ι → ℝ → ℝ → ℂ) (k : ι → ℝ) : ℂ :=
  ∫ z, K z * ∏ i, (a i (k i) y -
    phase (-(lambda * k i * z.1)) * a i (k i) (y - z.2)) ∂strip

omit [DecidableEq ι] in
lemma phase_sum (x : ℝ) (k : ι → ℝ) :
    phase ((∑ i, k i) * x) = ∏ i, phase (k i * x) := by
  simp only [phase, Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

omit [DecidableEq ι] in
theorem integral_mode (x : ℝ) (k : ι → ℝ) :
    (∫ z, integrand K lambda x y a k z ∂strip) =
      phase ((∑ i, k i) * x) * mode K lambda y a k := by
  rw [mode, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [integrand, delta_factored, Finset.prod_mul_distrib, phase_sum]
  ring

omit [SigmaFinite μ] in
/-- Absolute convergence at **each** frequency tuple, and the pointwise
sup estimate at height `y` in `nl:Msup`. -/
theorem mode_estimate (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (ha : Inputs μ s lambda y E a B) (hK : KernelBound (Fintype.card ι) α C y E K)
    (k : ι → ℝ) :
    Integrable (integrand K lambda x y a k) strip ∧
    ‖mode K lambda y a k‖ ≤ (∏ i, weight s lambda B i (k i)) *
      (C * 8 ^ Fintype.card ι * ∫ z, majorant α z ∂strip) := by
  have hg := ((majorant_integrable h₀ h₁).const_mul (C * 8 ^ Fintype.card ι)).const_mul
    (∏ i, weight s lambda B i (k i))
  have hm : Measurable (integrand K lambda x y a k) :=
    (integrand_measurable lambda x y hK.measurable ha.measurable).comp (f := fun z => (k,z))
      (by fun_prop)
  have hb := Eventually.of_forall (f := ae strip) (integrand_bound x h₀ ha hK k)
  refine ⟨hg.mono' hm.aestronglyMeasurable hb, ?_⟩
  have h := norm_integral_le_of_norm_le hg hb
  rw [integral_mode, norm_mul, norm_phase, one_mul, integral_const_mul, integral_const_mul] at h
  exact h

/-- Inverse Fourier integral of a single scalar coefficient. -/
def inverse (μ : Measure ℝ) (a : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ k, phase (k * x) * a k y ∂μ

omit [SigmaFinite μ] in
theorem inverse_integrable (x : ℝ) (ha : Inputs μ s lambda y E a B)
    (i : ι) {u : ℝ} (hu : u ∈ E) :
    Integrable (fun k => phase (k * x) * a i k u) μ := by
  have hm : Measurable (fun k => a i k u) :=
    (ha.measurable i).comp (f := fun k => (k, u)) (by fun_prop)
  refine (weight_integrable ha.free ha.weighted i).mono'
    (Measurable.aestronglyMeasurable (by unfold phase; fun_prop))
    (Eventually.of_forall fun k => ?_)
  rw [norm_mul, norm_phase, one_mul]
  have hb := ha.bound i k u hu
  unfold weight
  split
  · have hl := ha.scale
    exact hb.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hb) (by simp; positivity))
  · exact hb

/-- Integrating first in frequency produces exactly the product of the
physical differences, including the term at the shifted point. -/
theorem integral_physical (x : ℝ) (ha : Inputs μ s lambda y E a B)
    (hK : KernelBound (Fintype.card ι) α C y E K) (z : ℝ × ℝ) :
    (∫ k, integrand K lambda x y a k z ∂frequencies ι μ) =
      K z * ∏ i, (inverse μ (a i) x y - inverse μ (a i) (x - lambda * z.1) (y - z.2)) := by
  unfold integrand
  rw [integral_const_mul]
  by_cases hz : K z = 0
  · simp [hz]
  congr 1
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (μ := fun _ : ι => μ)
    (fun i k => delta lambda x y (a i) k z)]
  apply Finset.prod_congr rfl
  intro i _
  exact integral_sub (inverse_integrable x ha i ha.height)
    (inverse_integrable (x-lambda*z.1) ha i (hK.support z hz))

/-- The inversion in (3.19)–(3.20), with absolute convergence on
both sides and justified interchange. This uses the two free inputs and
all `n-2` paid inputs at the **same** frequency tuple. -/
theorem inversion (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (ha : Inputs μ s lambda y E a B) (hK : KernelBound (Fintype.card ι) α C y E K) :
    let spectral := fun k : ι → ℝ => phase ((∑ i, k i) * x) * mode K lambda y a k
    let physical := fun z : ℝ × ℝ => K z * ∏ i,
      (inverse μ (a i) x y - inverse μ (a i) (x - lambda * z.1) (y - z.2))
    Integrable spectral (frequencies ι μ) ∧ Integrable physical strip ∧
    (∫ k, spectral k ∂frequencies ι μ) = ∫ z, physical z ∂strip := by
  have hi := (integrand_integrable x h₀ h₁ ha hK).1
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall (integral_mode x)),
    hi.integral_prod_right.congr (Eventually.of_forall (integral_physical x ha hK)), ?_⟩
  have heq := integral_integral_swap hi
  simp_rw [integral_mode, integral_physical x ha hK] at heq
  exact heq

/-- A C¹ bound on each of the two profile intervals gives the Lipschitz
estimate required in `Inputs`, even when the arguments lie on opposite
components. This only uses separation by at least one. -/
theorem profile_difference {Jp Jm : Set ℝ} (hp : Convex ℝ Jp) (hm : Convex ℝ Jm)
    (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|)
    {g : ℝ → ℂ} {b : ℝ} (hg : ∀ t ∈ Jp ∪ Jm, ‖g t‖ ≤ b)
    (hd : ∀ J ∈ ({Jp, Jm} : Set (Set ℝ)), DifferentiableOn ℝ g J ∧
      ∀ t ∈ J, ‖derivWithin g J t‖ ≤ b)
    {u v : ℝ} (hu : u ∈ Jp ∪ Jm) (hv : v ∈ Jp ∪ Jm) :
    ‖g u - g v‖ ≤ 2 * |u-v| * b := by
  have hb := (norm_nonneg _).trans (hg _ hu)
  have hdiff (hh : 1 ≤ |u-v|) : ‖g u - g v‖ ≤ 2 * |u-v| * b := by
    refine (norm_sub_le ..).trans ((add_le_add (hg _ hu) (hg _ hv)).trans ?_)
    nlinarith
  have hsame (J : Set ℝ) (hJ : J ∈ ({Jp, Jm} : Set (Set ℝ))) (hc : Convex ℝ J)
      (hu' : u ∈ J) (hv' : v ∈ J) : ‖g u - g v‖ ≤ 2 * |u-v| * b := by
    refine (hc.norm_image_sub_le_of_norm_derivWithin_le (hd J hJ).1 (hd J hJ).2 hv' hu').trans ?_
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u-v)]
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact hsame Jp (by simp) hp hu hv
  · exact hdiff (hsep _ hu _ hv)
  · exact hdiff (by rw [abs_sub_comm]; exact hsep _ hv _ hu)
  · exact hsame Jm (by simp) hm hu hv

/-- The two components of the profile are more than one unit apart. -/
theorem profile_separation {ε u v : ℝ} (hε : ε ≤ 1/10)
    (hu : u ∈ Icc (1-ε) (1+ε)) (hv : v ∈ Icc (-1-ε) (-1+ε)) :
    1 ≤ |u-v| :=
  le_trans (by linarith [hu.1,hv.2] : 1 ≤ u-v) (le_abs_self _)

/-- Convert the Cauchy estimate for order `m=n-1` to the bound needed
in the integral. The factorial division cancels the order growth. -/
theorem normalized_kernel {m : ℕ} {c Q : ℝ} {q G : ℂ} {z : ℝ × ℝ}
    (hc : 0 ≤ c) (hq : ‖q‖ ≤ Q)
    (hg : ‖G‖ ≤ 2 * c * (m.factorial : ℝ) * 4^m * ‖z‖ ^ (-α - (m : ℝ))) :
    ‖-(q * G) / ((m+1).factorial : ℂ)‖ ≤
      c * Q * 4^(m+1) * ‖z‖ ^ (-α - ((m+1 : ℕ) : ℝ) + 1) := by
  have hQ := (norm_nonneg _).trans hq
  have hfac : 0 < ((m+1).factorial : ℝ) := by positivity
  rw [norm_div, norm_neg, norm_mul, Complex.norm_natCast, div_le_iff₀ hfac]
  refine (mul_le_mul hq hg (norm_nonneg _) hQ).trans ?_
  rw [show -α - ((m+1 : ℕ) : ℝ) + 1 = -α - (m : ℝ) by push_cast; ring, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hpos : 0 ≤ c * Q * (m.factorial : ℝ) * 4^m * ‖z‖ ^ (-α - (m : ℝ)) := by positivity
  linarith [mul_nonneg hm hpos]

/-- The original frequency expression in (3.19). -/
def spectral (K : ℝ × ℝ → ℂ) (lambda y : ℝ) (a : ι → ℝ → ℝ → ℂ)
    (x : ℝ) (k : ι → ℝ) : ℂ :=
  phase ((∑ j, k j) * x) * mode K lambda y a k

/-- Change just the `i`th input to its horizontal derivative in Fourier
variables, leaving all other coefficients untouched. -/
def differentiate (a : ι → ℝ → ℝ → ℂ) (i j : ι) (k y : ℝ) : ℂ :=
  (if j = i then Complex.I * k else 1) * a j k y

theorem mode_differentiate (i : ι) (k : ι → ℝ) :
    mode K lambda y (differentiate a i) k =
      (Complex.I * k i) * mode K lambda y a k := by
  unfold mode
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let D (j : ι) := a j (k j) y - phase (-(lambda * k j * z.1)) * a j (k j) (y-z.2)
  let c (j : ι) := if j = i then Complex.I * k j else 1
  have heq (j : ι) : differentiate a i j (k j) y -
      phase (-(lambda * k j * z.1)) * differentiate a i j (k j) (y-z.2) = c j * D j := by
    unfold differentiate c D
    ring
  have hc : (∏ j, c j) = Complex.I * k i := by
    unfold c
    exact Fintype.prod_ite_eq' i (fun j => Complex.I * k j)
  simp_rw [heq]
  rw [Finset.prod_mul_distrib, hc]
  change K z * (_ * ∏ j, D j) = _ * (K z * ∏ j, D j)
  ring

theorem spectral_sum (x : ℝ) (k : ι → ℝ) :
    (∑ i, spectral K lambda y (differentiate a i) x k) =
      (Complex.I * (↑(∑ j, k j) : ℂ)) * spectral K lambda y a x k := by
  simp only [spectral, mode_differentiate, ← Finset.mul_sum, ← Finset.sum_mul,
    Complex.ofReal_sum]
  ring

theorem spectral_derivative (x : ℝ) (k : ι → ℝ) :
    HasDerivAt (fun u => spectral K lambda y a u k)
      (∑ i, spectral K lambda y (differentiate a i) x k) x := by
  rw [spectral_sum]
  have hd := (((hasDerivAt_const_mul (x := x) (∑ j, k j)).ofReal_comp.const_mul
    Complex.I).cexp).mul_const (mode K lambda y a k)
  convert! hd using 1
  unfold spectral phase
  ring

/-- The horizontal formula in `nl:leibf`. Each differentiated input
admits its own free pair and envelope. This gives domination uniformly
in `x`, with finite mass before the derivative is interchanged. -/
theorem horizontal (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (ha : Inputs μ s lambda y E a B) (hK : KernelBound (Fintype.card ι) α C y E K)
    (hd : ∀ i, ∃ s' B', Inputs μ s' lambda y E (differentiate a i) B') :
    HasDerivAt (fun u => ∫ k, spectral K lambda y a u k ∂frequencies ι μ)
      (∑ i, ∫ k, spectral K lambda y (differentiate a i) x k ∂frequencies ι μ) x := by
  let F' (u : ℝ) (k : ι → ℝ) := ∑ i, spectral K lambda y (differentiate a i) u k
  have hint (i : ι) : Integrable (spectral K lambda y (differentiate a i) x) (frequencies ι μ) := by
    obtain ⟨s',B',hi⟩ := hd i
    exact (inversion x h₀ h₁ hi hK).1
  have hsum : Integrable (F' x) (frequencies ι μ) := integrable_finsetSum _ (fun i _ => hint i)
  have hnorm (u : ℝ) (k : ι → ℝ) : ‖F' u k‖ ≤ ‖F' x k‖ := by
    unfold F'
    rw [spectral_sum, spectral_sum]
    simp only [spectral, norm_mul, norm_phase, one_mul, le_refl]
  rw [← integral_finsetSum _ (f := fun i => spectral K lambda y (differentiate a i) x)
    (fun i _ => hint i)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := spectral K lambda y a) (F' := F') (x₀ := x) (s := univ) Filter.univ_mem
    (Eventually.of_forall fun u => (inversion u h₀ h₁ ha hK).1.aestronglyMeasurable)
    (inversion x h₀ h₁ ha hK).1 hsum.aestronglyMeasurable
    (Eventually.of_forall fun k u _ => hnorm u k) hsum.norm
    (Eventually.of_forall fun k u _ => spectral_derivative u k)).2


open scoped Topology

variable {L : ℝ → ℝ × ℝ → ℂ}

omit [SigmaFinite μ] [DecidableEq ι] in
/-- Continuity in height for the fixed `(r,v)` integrand. At a zero of
the cutoff coefficient, boundedness on its support suffices, with no
assumption on the off-profile extension of the inputs. -/
theorem integrand_continuousOn (x : ℝ) (k : ι → ℝ) (z : ℝ × ℝ)
    (ha : ∀ y ∈ E, Inputs μ s lambda y E a B)
    (hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α C y E (L y))
    (hac : ∀ i k, ContinuousOn (a i k) E) (hc : ContinuousOn (fun y => L y z) E) :
    ContinuousOn (fun y => integrand (L y) lambda x y a k z) E := by
  intro y hy
  have ht : Tendsto (fun u => L u z) (𝓝[E] y) (𝓝 (L y z)) := hc y hy
  change Tendsto (fun u => integrand (L u) lambda x u a k z) (𝓝[E] y)
    (𝓝 (integrand (L y) lambda x y a k z))
  by_cases hz : L y z = 0
  · have he : integrand (L y) lambda x y a k z = 0 := by simp [integrand, hz]
    rw [he]
    let d := ∏ i, 2 * B i (k i)
    refine squeeze_zero_norm' (a := fun u => ‖L u z‖ * d) ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun u hu => ?_
      rw [integrand, norm_mul, norm_prod]
      by_cases h : L u z = 0
      · simp [h]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
      exact delta_free ((ha u hu).bound i (k i) u hu)
        ((ha u hu).bound i (k i) _ ((hL u hu).support z h))
    · simpa only [hz, norm_zero, zero_mul] using ht.norm.mul_const d
  have hshift : Tendsto (fun u => u - z.2) (𝓝[E] y) (𝓝[E] (y - z.2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_sub_right _).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin, ht.eventually_ne hz] with u hu hn
    exact (hL u hu).support z hn
  refine ht.mul (tendsto_finsetProd _ (fun i _ => ?_))
  have h₁ := (hac i (k i) y hy).tendsto
  have h₂ := (hac i (k i) _ ((hL y hy).support z hz)).tendsto.comp hshift
  exact (tendsto_const_nhds.mul h₁).sub (tendsto_const_nhds.mul h₂)

omit [SigmaFinite μ] in
/-- The `C⁰(E)` assertion of Lemma 3.6, including continuity at the endpoints. -/
theorem spectral_continuousOn (x : ℝ) (k : ι → ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (ha : ∀ y ∈ E, Inputs μ s lambda y E a B)
    (hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α C y E (L y))
    (hac : ∀ i k, ContinuousOn (a i k) E) (hc : ∀ z, ContinuousOn (fun y => L y z) E) :
    ContinuousOn (fun y => spectral (L y) lambda y a x k) E := by
  have hg := ((majorant_integrable h₀ h₁).const_mul (C * 8 ^ Fintype.card ι)).const_mul
    (∏ i, weight s lambda B i (k i))
  simp_rw [spectral, ← integral_mode]
  exact continuousOn_of_dominated
    (F := fun u z => integrand (L u) lambda x u a k z)
    (fun u hu => (mode_estimate x h₀ h₁ (ha u hu) (hL u hu) k).1.aestronglyMeasurable)
    (fun u hu => Eventually.of_forall (integrand_bound x h₀ (ha u hu) (hL u hu) k))
    hg (Eventually.of_forall fun z => integrand_continuousOn x k z ha hL hac (hc z))

/-- Bochner integrability of the whole coefficient of (3.19) as a
continuous function of height. Its integral evaluated at each height
is the physical expression of (3.20). -/
theorem continuous_inversion [CompactSpace E] [Nonempty E]
    (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (ha : ∀ y ∈ E, Inputs μ s lambda y E a B)
    (hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α C y E (L y))
    (hac : ∀ i k, ContinuousOn (a i k) E) (hc : ∀ z, ContinuousOn (fun y => L y z) E) :
    ∃ f : (ι → ℝ) → C(E, ℂ),
      (∀ k y, f k y = spectral (L y) lambda y a x k) ∧
      Integrable f (frequencies ι μ) ∧
      ∀ y : E, (∫ k, f k ∂frequencies ι μ) y =
        ∫ z, L y z * ∏ i, (inverse μ (a i) x y -
          inverse μ (a i) (x - lambda * z.1) ((y:ℝ) - z.2)) ∂strip := by
  let f : (ι → ℝ) → C(E, ℂ) := fun k =>
    ⟨_, continuousOn_iff_continuous_domRestrict.mp (spectral_continuousOn x k h₀ h₁ ha hL hac hc)⟩
  have hm : Measurable f := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    change Measurable (fun k => phase ((∑ i, k i) * x) * mode (L y) lambda y a k)
    simp_rw [← integral_mode]
    exact (integrand_measurable lambda x y (hL y y.property).measurable
      (ha y y.property).measurable).stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨y, hy⟩ := ‹Nonempty E›.some
  have hw := weight_integrable (ha y hy).free (ha y hy).weighted
  have hp : Integrable (fun k : ι → ℝ => ∏ i, weight s lambda B i (k i)) (frequencies ι μ) :=
    Integrable.fintype_prod hw
  have hi : Integrable f (frequencies ι μ) := by
    apply (hp.mul_const (C * 8 ^ Fintype.card ι * ∫ z, majorant α z ∂strip)).mono'
      hm.aestronglyMeasurable
    refine Eventually.of_forall fun k => (ContinuousMap.norm_le_of_nonempty _).mpr ?_
    intro u
    change ‖phase ((∑ i, k i) * x) * mode (L u) lambda u a k‖ ≤ _
    rw [norm_mul, norm_phase, one_mul]
    exact (mode_estimate x h₀ h₁ (ha u u.property) (hL u u.property) k).2
  refine ⟨f, fun _ _ => rfl, hi, fun u => ?_⟩
  rw [ContinuousMap.integral_apply hi]
  exact (inversion x h₀ h₁ (ha u u.property) (hL u u.property)).2.2

/-- Differentiation under an integral on a closed interval, including
both one-sided derivatives. The derivative bound is uniform only on
the specified convex component. -/
theorem derivative_within_integral {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {J : Set ℝ} (hj : Convex ℝ J) (hy : y ∈ J)
    {F D : ℝ → X → ℂ} {b : X → ℝ}
    (hi : ∀ u ∈ J, Integrable (F u) ν)
    (hd : ∀ k, ∀ u ∈ J, HasDerivWithinAt (fun t => F t k) (D u k) J u)
    (hb : ∀ k, ∀ u ∈ J, ‖D u k‖ ≤ b k) (hbi : Integrable b ν) :
    HasDerivWithinAt (fun t => ∫ k, F t k ∂ν) (∫ k, D y k ∂ν) J y := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let S (t : ℝ) (k : X) := slope (fun u => F u k) y t
  have hlim : Tendsto (fun t => ∫ k, S t k ∂ν) (𝓝[J \ {y}] y) (𝓝 (∫ k, D y k ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hbi ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((hi t ht.1).sub (hi y hy)).smul ((t-y)⁻¹)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun k => ?_
      have hpos : 0 < ‖t-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht.2)
      unfold S
      rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ hpos, mul_comm]
      exact hj.norm_image_sub_le_of_norm_hasDerivWithin_le (hd k) (hb k) hy ht.1
    · exact Eventually.of_forall fun k => hasDerivWithinAt_iff_tendsto_slope.mp (hd k y hy)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [S, slope_def_module, integral_smul, integral_sub (hi t ht.1) (hi y hy)]

/-- The ordinary product rule on the integrand after replacing `y'` by
`y-v`. It differentiates only the coefficient and the input functions. -/
theorem vertical_product_rule {da : ι → ℝ → ℝ → ℂ} {dL : ℝ → ℝ × ℝ → ℂ} {J : Set ℝ}
    (x : ℝ) (k : ι → ℝ) (z : ℝ × ℝ)
    (ha : ∀ i, HasDerivWithinAt (a i (k i)) (da i (k i) y) J y)
    (hb : ∀ i, HasDerivAt (a i (k i)) (da i (k i) (y-z.2)) (y-z.2))
    (hL : HasDerivWithinAt (fun u => L u z) (dL y z) J y) :
    HasDerivWithinAt (fun u => integrand (L u) lambda x u a k z)
      (integrand (dL y) lambda x y a k z +
        ∑ i, integrand (L y) lambda x y (update a i (da i)) k z) J y := by
  have hδ (i : ι) : HasDerivWithinAt (fun u => delta lambda x u (a i) (k i) z)
      (delta lambda x y (da i) (k i) z) J y := by
    have h := (hb i).scomp y ((hasDerivAt_id' y).sub_const z.2)
    simp only [Function.comp_def, one_smul] at h
    exact ((ha i).const_mul _).sub (h.const_mul _).hasDerivWithinAt
  have ht := HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (f := fun i u => delta lambda x u (a i) (k i) z) (fun i _ => hδ i)
  convert! hL.mul ht using 1
  unfold integrand
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i : i ∈ (Finset.univ : Finset ι)),
    Function.update_self]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- The hypothesis checked separately on each term of a derivative.
The constants, free pair and majorants are uniform on one component `J`. -/
def Admissible (μ : Measure ℝ) (α lambda : ℝ) (J E : Set ℝ)
    (L : ℝ → ℝ × ℝ → ℂ) (a : ι → ℝ → ℝ → ℂ) : Prop :=
  ∃ s B C, ∀ y ∈ J, Inputs μ s lambda y E a B ∧ KernelBound (Fintype.card ι) α C y E (L y)

variable {J : Set ℝ}

/-- Joint physical and frequency measure. -/
abbrev joint (ι : Type*) [Fintype ι] (μ : Measure ℝ) : Measure ((ι → ℝ) × ℝ × ℝ) :=
  (frequencies ι μ).prod strip

/-- Uncurried integrand of (3.19). -/
def raw (L : ℝ → ℝ × ℝ → ℂ) (lambda x : ℝ) (a : ι → ℝ → ℝ → ℂ) (u : ℝ) :
    ((ι → ℝ) × ℝ × ℝ) → ℂ := uncurry (integrand (L u) lambda x u a)

omit [DecidableEq ι] in
theorem joint_eq (x : ℝ) (h : Integrable (raw L lambda x a y) (joint ι μ)) :
    (∫ p, raw L lambda x a y p ∂joint ι μ) =
      ∫ k, spectral (L y) lambda y a x k ∂frequencies ι μ := by
  rw [integral_prod _ h]
  exact integral_congr_ae (Eventually.of_forall (integral_mode x))

omit [DecidableEq ι] in
theorem Admissible.integrable (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (h : Admissible μ α lambda J E L a) (hy : y ∈ J) :
    Integrable (raw L lambda x a y) (joint ι μ) := by
  classical
  obtain ⟨s,B,C,H⟩ := h
  exact (integrand_integrable x h₀ h₁ (H y hy).1 (H y hy).2).1

omit [DecidableEq ι] in
theorem Admissible.domination (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (h : Admissible μ α lambda J E L a) (hy : y ∈ J) :
    ∃ b, Integrable b (joint ι μ) ∧ ∀ p, ∀ u ∈ J, ‖raw L lambda x a u p‖ ≤ b p := by
  classical
  obtain ⟨s,B,C,H⟩ := h
  have hw := weight_integrable (H y hy).1.free (H y hy).1.weighted
  exact ⟨_, (product_majorant h₀ h₁ (C * 8 ^ Fintype.card ι) hw).1,
    fun p u hu => integrand_bound x h₀ (H u hu).1 (H u hu).2 p.1 p.2⟩

omit [SigmaFinite μ] in
/-- At the edge of the profile the factors evaluated at the shifted point
may be extended arbitrarily. The derivative of the product still vanishes
when the coefficient and its derivative vanish there. -/
theorem vertical_profile_rule {da : ι → ℝ → ℝ → ℂ} {dL : ℝ → ℝ × ℝ → ℂ}
    (x : ℝ) (k : ι → ℝ) (z : ℝ × ℝ) (hy : y ∈ J) (hJ : J ⊆ E)
    (ha : ∀ i k, ∀ u ∈ E, HasDerivWithinAt (a i k) (da i k u) E u)
    (hL : HasDerivWithinAt (fun u => L u z) (dL y z) J y)
    (hv : y - z.2 ∉ interior E → L y z = 0 ∧ dL y z = 0)
    (h : Admissible μ α lambda J E L a) :
    HasDerivWithinAt (fun u => integrand (L u) lambda x u a k z)
      (integrand (dL y) lambda x y a k z +
        ∑ i, integrand (L y) lambda x y (update a i (da i)) k z) J y := by
  by_cases hz : y - z.2 ∈ interior E
  · exact vertical_product_rule x k z (fun i => (ha i (k i) y (hJ hy)).mono hJ)
      (fun i => (ha i (k i) _ (interior_subset hz)).hasDerivAt (mem_interior_iff_mem_nhds.mp hz)) hL
  obtain ⟨hz₀,hz₁⟩ := hv hz
  obtain ⟨s,B,C,H⟩ := h
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hk := hasDerivWithinAt_iff_tendsto_slope.mp hL
  rw [hz₁] at hk
  simp only [integrand, hz₀, hz₁, zero_mul, Finset.sum_const_zero, add_zero]
  let d := ∏ i, 2 * B i (k i)
  refine squeeze_zero_norm' (a := fun t => ‖slope (fun u => L u z) y t‖ * d) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_module, hz₀, zero_mul, sub_zero, norm_smul, norm_mul, norm_prod]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hn : L t z = 0
    · simp [hn]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
    exact delta_free ((H t ht.1).1.bound i (k i) t (hJ ht.1))
      ((H t ht.1).1.bound i (k i) _ ((H t ht.1).2.support z hn))
  · simpa only [norm_zero, zero_mul] using hk.norm.mul_const d

/-- The first-order vertical identity in `nl:leibf` on either closed
component. Each term has its own `Admissible` witness. At the two
boundaries of each profile interval, the vanishing of the weight and
its derivative makes an arbitrary off-profile extension harmless. -/
theorem vertical {da : ι → ℝ → ℝ → ℂ} {dL : ℝ → ℝ × ℝ → ℂ}
    (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1) (hj : Convex ℝ J) (hy : y ∈ J)
    (hJ : J ⊆ E) (ha : ∀ i k, ∀ u ∈ E, HasDerivWithinAt (a i k) (da i k u) E u)
    (hv : ∀ z, ∀ u ∈ J, u - z.2 ∉ interior E → L u z = 0 ∧ dL u z = 0)
    (hL : ∀ z, ∀ u ∈ J, HasDerivWithinAt (fun t => L t z) (dL u z) J u)
    (h : Admissible μ α lambda J E L a)
    (hq : Admissible μ α lambda J E dL a)
    (hd : ∀ i, Admissible μ α lambda J E L (update a i (da i))) :
    HasDerivWithinAt (fun t => ∫ k, spectral (L t) lambda t a x k ∂frequencies ι μ)
      ((∫ k, spectral (dL y) lambda y a x k ∂frequencies ι μ) +
        ∑ i, ∫ k, spectral (L y) lambda y (update a i (da i)) x k ∂frequencies ι μ) J y := by
  obtain ⟨bq,hbq,hqle⟩ := hq.domination x h₀ h₁ hy
  choose b hb hle using fun i => (hd i).domination x h₀ h₁ hy
  let T (i : ι) := raw L lambda x (update a i (da i))
  let D (u : ℝ) (p : (ι → ℝ) × ℝ × ℝ) := raw dL lambda x a u p + ∑ i, T i u p
  have hbound : ∀ p, ∀ u ∈ J, ‖D u p‖ ≤ bq p + ∑ i, b i p := by
    intro p u hu
    unfold D
    refine (norm_add_le ..).trans (add_le_add (hqle p u hu) ?_)
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => hle i p u hu)
  have hdiff : ∀ p, ∀ u ∈ J, HasDerivWithinAt
      (fun t => raw L lambda x a t p) (D u p) J u :=
    fun p u hu => vertical_profile_rule x p.1 p.2 hu hJ ha (hL p.2 u hu) (hv p.2 u hu) h
  have hmain := derivative_within_integral hj hy
    (F := raw L lambda x a) (D := D)
    (fun _ hu => h.integrable x h₀ h₁ hu) hdiff hbound
    (hbq.add (integrable_finsetSum _ (fun i _ => hb i)))
  have hT : ∀ i, Integrable (T i y) (joint ι μ) := fun i => (hd i).integrable x h₀ h₁ hy
  have heq : (∫ p, D y p ∂joint ι μ) =
      (∫ k, spectral (dL y) lambda y a x k ∂frequencies ι μ) +
        ∑ i, ∫ k, spectral (L y) lambda y (update a i (da i)) x k ∂frequencies ι μ := by
    unfold D
    rw [integral_add (hq.integrable x h₀ h₁ hy)
      (integrable_finsetSum _ (f := fun i => T i y) (fun i _ => hT i)),
      integral_finsetSum _ (f := fun i => T i y) (fun i _ => hT i),
      joint_eq x (hq.integrable x h₀ h₁ hy)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => joint_eq x ((hd i).integrable x h₀ h₁ hy))
  rw [heq] at hmain
  exact hmain.congr_of_mem (fun _ hu => (joint_eq x (h.integrable x h₀ h₁ hu)).symm) hy

/-- Return from `v=y-y'` to the original coordinates, using the zero
extension of the integrand outside the profile. -/
theorem physical_coordinates {F : ℝ × ℝ → ℂ}
    (hF : Integrable F strip) (hs : ∀ z, F z ≠ 0 → y-z.2 ∈ E)
    (hE : ∀ t ∈ E, |y-t| ≤ 3) :
    (∫ z, F z ∂strip) = ∫ r : ℝ, ∫ t in E, F (r, y-t) := by
  rw [integral_prod _ hF]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have h₁ : ∀ v ∉ Icc (-3 : ℝ) 3, F (r,v) = 0 := by
    intro v hv
    by_contra h
    have h' := hE _ (hs (r,v) h)
    apply hv
    exact abs_le.mp (by simpa using h')
  have h₂ : ∀ t ∉ E, F (r,y-t) = 0 := by
    intro t ht
    by_contra h
    exact ht (by simpa using hs (r,y-t) h)
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  exact (integral_sub_left_eq_self (fun v => F (r,v)) volume y).symm

/-- The original double integrals, in the order displayed in the article. -/
theorem inversion_original (x : ℝ) (h₀ : 0 < α) (h₁ : α < 1)
    (ha : Inputs μ s lambda y E a B) (hK : KernelBound (Fintype.card ι) α C y E K)
    (hE : ∀ t ∈ E, |y-t| ≤ 3) :
    (∫ k, spectral K lambda y a x k ∂frequencies ι μ) =
      ∫ r : ℝ, ∫ t in E, K (r, y-t) * ∏ i,
        (inverse μ (a i) x y - inverse μ (a i) (x - lambda * r) t) := by
  obtain ⟨_,hi,he⟩ := inversion x h₀ h₁ ha hK
  refine he.trans ?_
  have hcoords := physical_coordinates hi (fun z hn => hK.support z (left_ne_zero_of_mul hn)) hE
  simpa using hcoords

end Gsqg.Multilinear
