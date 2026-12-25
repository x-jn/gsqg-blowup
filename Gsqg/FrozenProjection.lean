module

public import Gsqg.FrozenPositive
public import Gsqg.WeightedBlock

@[expose] public section

/-!
# Compression to the two symmetries of a strip

For (fr:D)(i), extend φf from E₊ by even or odd reflection and by zero
elsewhere. Its full-line quadratic form is twice the positive-branch
operator form. Strict ordering of the full-line kernels therefore gives
strict ordering for both of the difference operators.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder

namespace Gsqg.FrozenProjection

open Weighted WeightedBlock FrozenPositive

variable (F : Front)

/-- A signed extension supported on the two branches. -/
def extend (s : ℝ) (f : H F) (x : ℝ) : ℂ :=
  if x ∈ plus F then mulProfile F f x
  else if -x ∈ plus F then (s : ℂ) * mulProfile F f (-x) else 0

theorem extend_right (s : ℝ) (f : H F) {x : ℝ} (hx : x ∈ plus F) :
    extend F s f x = mulProfile F f x := ite_eq_left hx

theorem extend_left (s : ℝ) (f : H F) {x : ℝ} (hx : x ∈ plus F) :
    extend F s f (-x) = (s : ℂ) * mulProfile F f x := by
  have hn : -x ∉ plus F := by
    intro h
    linarith [(slab F hx).1, (slab F h).1]
  simp [extend, hn, hx]

theorem extend_zero (s : ℝ) (f : H F) (x : ℝ) (hx : x ∉ both F) :
    extend F s f x = 0 := by
  have hr : x ∉ plus F := fun h => hx (Or.inl h)
  have hl : -x ∉ plus F := fun h => hx (Or.inr h)
  simp [extend, hr, hl]

theorem extend_measurable (s : ℝ) (f : H F) : Measurable (extend F s f) := by
  have hh : MeasurableSet (plus F) := measurableSet_Icc
  unfold extend
  apply Measurable.ite hh (measurable_mulProfile F f)
  apply Measurable.ite (hh.preimage measurable_neg) _ measurable_const
  exact measurable_const.mul ((measurable_mulProfile F f).comp measurable_neg)

theorem extend_compact (s : ℝ) (f : H F) : CompactAE (extend F s f) := by
  refine ⟨Icc (-2) 2, isCompact_Icc, ae_of_all _ ?_⟩
  intro x hx
  apply extend_zero
  intro hm
  apply hx
  rcases hm with h | h
  · constructor <;> linarith [(slab F h).1, (slab F h).2]
  · change -x ∈ plus F at h
    constructor <;> linarith [(slab F h).1, (slab F h).2]

theorem extend_mem (s : ℝ) (f : H F) : MemLp (extend F s f) 2 volume := by
  have hp : MemLp (mulProfile F f) 2 (μ F) := by
    obtain ⟨C, hC⟩ := (show IsCompact (plus F) from isCompact_Icc).exists_bound_of_continuousOn
      F.smooth.continuous.continuousOn
    refine ((Lp.memLp f).norm.const_mul C).mono'
      (measurable_mulProfile F f).aestronglyMeasurable ?_
    filter_upwards [ae_plus F] with x hx
    rw [mulProfile, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC _ hx) (norm_nonneg _)
  have hm : MeasurableSet (both F) := measurableSet_Icc.union
    (measurableSet_Icc.preimage measurable_neg)
  have he : (both F).indicator (extend F s f) = extend F s f := by
    ext1 x
    by_cases hx : x ∈ both F
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, extend_zero F s f x hx]
  rw [← he, memLp_indicator_iff_restrict hm.nullMeasurableSet]
  change MemLp _ 2 (ν F)
  rw [measure_split, memLp_add_measure, measurableEmbedding_neg.memLp_map_measure_iff]
  constructor
  · exact hp.ae_eq ((ae_plus F).mono fun x hx => (extend_right F s f hx).symm)
  · exact (hp.const_mul (s : ℂ)).ae_eq
      ((ae_plus F).mono fun x hx => (extend_left F s f hx).symm)

theorem extend_ne (s : ℝ) (f : H F) (hn : f ≠ 0) : ¬ extend F s f =ᵐ[volume] 0 := by
  intro he
  apply hn
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_plus F, ae_pos F, he.filter_mono (ae_mono Measure.restrict_le_self)]
    with x hx hp hz
  change extend F s f x = 0 at hz
  rw [extend_right F s f hx, mulProfile] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hp.2.ne')

/-- Reflect an absolutely integrable function supported on the two branches. -/
lemma fold {h : ℝ → ℂ} (hi : Integrable h) (hz : ∀ x, x ∉ both F → h x = 0) :
    (∫ x, h x) = ∫ x, h x + h (-x) ∂μ F := by
  have hn : Integrable h (ν F) := hi.restrict
  rw [measure_split, integrable_add_measure] at hn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change (∫ x, h x ∂ν F) = _
  rw [measure_split, integral_add_measure hn.1 hn.2, measurableEmbedding_neg.integral_map]
  exact (integral_add hn.1 (measurableEmbedding_neg.integrable_map_iff.mp hn.2)).symm

variable (r : Regime)

def integrand (s : ℝ) (f : H F) (x y : ℝ) : ℂ :=
  conj (extend F s f x) * (FrozenKernel.G r.α r.κ (x-y) : ℂ) * extend F s f y

lemma integrand_row (s : ℝ) (f : H F) (x : ℝ) : Integrable (integrand F r s f x) := by
  have hm := extend_measurable F s f
  have he := (extend_compact F s f).integrable (extend_mem F s f)
  have hg := FrozenKernel.G_continuous r.hα r.h1 r.hk.le
  refine (he.norm.const_mul (‖extend F s f x‖ * (FrozenKernel.g r.α * r.κ ^ (r.α-1)))).mono'
    (by unfold integrand; fun_prop) ?_
  filter_upwards with y
  rw [integrand, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (FrozenKernel.G_high r.hα r.h1 r.hk _) (norm_nonneg _))
    (norm_nonneg _)

lemma folded_row (s : ℝ) (f : H F) {x : ℝ} (hx : x ∈ plus F) :
    (∫ y, integrand F r s f x y) =
      ∫ y, pairing F (kernel F (physical r).G s) f f (x,y) ∂μ F := by
  rw [fold F (integrand_row F r s f x) (by
    intro y hy
    rw [integrand, extend_zero F s f y hy, mul_zero])]
  apply integral_congr_ae
  filter_upwards [ae_plus F] with y hy
  simp only [integrand, extend_right F s f hx, extend_right F s f hy, extend_left F s f hy,
    sub_neg_eq_add, pairing, kernel, M, physical, physicalKernel, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

lemma folded_row_neg (s : ℝ) (hs : s = 1 ∨ s = -1) (f : H F) {x : ℝ} (hx : x ∈ plus F) :
    (∫ y, integrand F r s f (-x) y) =
      ∫ y, pairing F (kernel F (physical r).G s) f f (x,y) ∂μ F := by
  rw [fold F (integrand_row F r s f (-x)) (by
    intro y hy
    rw [integrand, extend_zero F s f y hy, mul_zero])]
  apply integral_congr_ae
  filter_upwards [ae_plus F] with y hy
  have h₁ : -x-y = -(x+y) := by ring
  have h₂ : -x- -y = -(x-y) := by ring
  simp only [integrand, extend_left F s f hx, extend_right F s f hy, extend_left F s f hy,
    h₁, h₂, FrozenKernel.G_even, pairing, kernel, M, physical, physicalKernel,
    Complex.ofReal_add, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  rcases hs with rfl | rfl <;> push_cast <;> ring

/-- Full-line integration yields twice the form on the positive branch. -/
theorem compressed (s : ℝ) (hs : s = 1 ∨ s = -1) (f : H F) (hn : f ≠ 0) :
    form r.α r.κ (extend F s f) = 2 * ⟪f, T F (physical r) s f⟫_ℂ := by
  have hpair := (heat_mix r.h1 r.hk (extend_compact F s f) (extend_mem F s f)
    (extend_measurable F s f) (extend_ne F s f hn)).2.1
  rw [Measure.volume_eq_prod] at hpair
  have hi : Integrable (fun x => ∫ y, integrand F r s f x y) := hpair.integral_prod_left
  have hz : ∀ x, x ∉ both F → (∫ y, integrand F r s f x y) = 0 := by
    intro x hx
    simp [integrand, extend_zero F s f x hx]
  change (∫ x, ∫ y, integrand F r s f x y) = 2 * ⟪f, operator F (kernel F (physical r).G s) f⟫_ℂ
  rw [fold F hi hz, operator_pairing, integral_prod _ (pairing_integrable F _ f f),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_plus F] with x hx
  rw [folded_row F r s f hx, folded_row_neg F r s hs f hx, two_mul]

theorem compressed_re (s : ℝ) (hs : s = 1 ∨ s = -1) (f : H F) (hn : f ≠ 0) :
    (form r.α r.κ (extend F s f)).re = 2 * Coercivity.form (T F (physical r) s) f := by
  rw [compressed F r s hs f hn]
  simp [Coercivity.form, Complex.mul_re]

theorem T_pos (s : ℝ) (hs : s = 1 ∨ s = -1) (f : H F) (hn : f ≠ 0) :
    0 < Coercivity.form (T F (physical r) s) f := by
  have hi := (kernels_v_fn r.h1 (half_pos r.hk) (half_lt_self r.hk) (extend_compact F s f)
    (extend_mem F s f) (extend_measurable F s f) (extend_ne F s f hn)).2
  have h := (Complex.lt_def.mp hi).1
  rw [compressed_re F r s hs f hn, Complex.zero_re] at h
  linarith

variable (r' : Regime)

theorem T_antitone (ha : r.α = r'.α) (hk : r.κ < r'.κ)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (f : H F) (hn : f ≠ 0) :
    Coercivity.form (T F (physical r') s) f < Coercivity.form (T F (physical r) s) f := by
  have hi := (kernels_v_fn r.h1 r.hk hk (extend_compact F s f)
    (extend_mem F s f) (extend_measurable F s f) (extend_ne F s f hn)).1
  have h := (Complex.lt_def.mp hi).1
  rw [compressed_re F r s hs f hn, ha, compressed_re F r' s hs f hn] at h
  linarith

/-- The independent change in B contributes at least 3/4 times the shear
increment, times the squared norm. -/
theorem U_increase (ha : r.α = r'.α) (hb : r.B ≤ r'.B) (f : H F) :
    (r'.B - r.B) * (3/4) * ‖f‖ ^ 2 ≤
      Coercivity.form (mult F (U F (physical r'))) f -
      Coercivity.form (mult F (U F (physical r))) f := by
  rw [mult_form, mult_form, ← integral_sub (mult_integrable F _ f) (mult_integrable F _ f),
    norm_sq_integral, ← integral_const_mul]
  refine integral_mono_ae ((sq_integrable F f).const_mul _) ((mult_integrable F _ f).sub
    (mult_integrable F _ f)) ?_
  filter_upwards [ae_plus F] with x hx
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he (r : Regime) : (U F (physical r)).value x = r.B * x +
      average F (fun y => FrozenKernel.G r.α 0 (x-y) + (-1) * FrozenKernel.G r.α 0 (x+y)) := rfl
  rw [he, he, ha, add_sub_add_right_eq_sub, ← sub_mul]
  exact mul_le_mul_of_nonneg_left (slab F hx).1 (sub_nonneg.mpr hb)

theorem difference_strictMono (ha : r.α = r'.α) (hk : r.κ ≤ r'.κ) (hb : r.B ≤ r'.B)
    (hne : r.κ < r'.κ ∨ r.B < r'.B) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (f : H F) (hn : f ≠ 0) :
    Coercivity.form (difference F (U F (physical r)) (kernel F (physical r).G s)) f <
      Coercivity.form (difference F (U F (physical r')) (kernel F (physical r').G s)) f := by
  have hform (r : Regime) :
      Coercivity.form (difference F (U F (physical r)) (kernel F (physical r).G s)) f =
      Coercivity.form (mult F (U F (physical r))) f - Coercivity.form (T F (physical r) s) f := by
    change (⟪f, mult F (U F (physical r)) f - T F (physical r) s f⟫_ℂ).re = _
    rw [inner_sub_right, Complex.sub_re]
    rfl
  rw [hform, hform]
  have hu := U_increase F r r' ha hb f
  rcases hk.eq_or_lt with he | hl
  · have hb' := hne.resolve_left he.not_lt
    have hp : 0 < (r'.B - r.B) * (3/4) * ‖f‖ ^ 2 :=
      mul_pos (mul_pos (sub_pos.mpr hb') (by norm_num)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
    have hT : Coercivity.form (T F (physical r) s) f =
        Coercivity.form (T F (physical r') s) f := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
      rw [← compressed_re F r s hs f hn, ← compressed_re F r' s hs f hn, ha, he]
    rw [hT]
    exact sub_lt_sub_right (sub_pos.mp (hp.trans_le hu)) _
  · have hp : 0 ≤ (r'.B - r.B) * (3/4) * ‖f‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (by norm_num)) (sq_nonneg _)
    linarith only [hp.trans hu, T_antitone F r r' ha hl s hs f hn]

/-- The strict quadratic-form comparison in (fr:D)(i). -/
theorem D_strictMono (ha : r.α = r'.α) (hk : r.κ ≤ r'.κ) (hb : r.B ≤ r'.B)
    (hne : r.κ < r'.κ ∨ r.B < r'.B) (f : H F) (hn : f ≠ 0) :
    Coercivity.form (D F (physical r)) f < Coercivity.form (D F (physical r')) f :=
  difference_strictMono F r r' ha hk hb hne 1 (Or.inl rfl) f hn

theorem K_strictMono (ha : r.α = r'.α) (hk : r.κ ≤ r'.κ) (hb : r.B ≤ r'.B)
    (hne : r.κ < r'.κ ∨ r.B < r'.B) (f : H F) (hn : f ≠ 0) :
    Coercivity.form (K F (physical r)) f < Coercivity.form (K F (physical r')) f :=
  difference_strictMono F r r' ha hk hb hne (-1) (Or.inr rfl) f hn


theorem T_nonneg (s : ℝ) (hs : s = 1 ∨ s = -1) : 0 ≤ T F (physical r) s := by
  have hsa : IsSelfAdjoint (T F (physical r) s) :=
    operator_selfAdjoint F _ (real_symmetry F _ (kernel_symmetric F _ s))
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, ?_⟩
  intro f
  change 0 ≤ RCLike.re ⟪T F (physical r) s f, f⟫_ℂ
  by_cases hn : f = 0
  · simp [hn]
  rw [inner_re_symm]
  exact (T_pos F r s hs f hn).le

theorem D_le_U : D F (physical r) ≤ mult F (U F (physical r)) :=
  sub_le_self _ (T_nonneg F r 1 (Or.inl rfl))

theorem K_le_U : K F (physical r) ≤ mult F (U F (physical r)) :=
  sub_le_self _ (T_nonneg F r (-1) (Or.inr rfl))

/-- Pointwise estimate with no thin-front assumption beyond ε ≤ 1/4. -/
theorem U_upper {x : ℝ} (hx : x ∈ plus F) :
    0 ≤ (U F (physical r)).value x ∧ (U F (physical r)).value x ≤ 5/4 * r.B + D₀ r.α := by
  have hv := average_bounds F (M_right (physical r).G₀ (-1) x)
    (fun _ hy => base_bounds F r hx hy)
  change 0 ≤ r.B*x + average F (M (physical r).G₀ (-1) x) ∧
    r.B*x + average F (M (physical r).G₀ (-1) x) ≤ _
  exact ⟨add_nonneg (mul_nonneg r.hB (by linarith [(slab F hx).1]))
    ((mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (d₀_pos r.hα r.h1).le).trans hv.1),
    add_le_add (by rw [mul_comm r.B]; exact mul_le_mul_of_nonneg_right (slab F hx).2 r.hB) hv.2⟩

theorem U_norm :
    ‖mult F (U F (physical r))‖ ≤ 5/4 * r.B + D₀ r.α := by
  have h0 := U_upper F r (one_mem F)
  apply ContinuousLinearMap.opNorm_le_bound _ (h0.1.trans h0.2)
  intro f
  have he (x : ℝ) (hx : x ∈ plus F) :
      |(U F (physical r)).value x - 0| ≤ 5/4 * r.B + D₀ r.α := by
    rw [sub_zero, abs_of_nonneg (U_upper F r hx).1]
    exact (U_upper F r hx).2
  simpa using mult_oscillation F _ he f

/-- Sharpen a kernel bound without changing the integral operator. -/
lemma op_bound (A : BoundedKernel F) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ plus F, ∀ y ∈ plus F, ‖A.M (x,y)‖ ≤ C) :
    ‖operator F A‖ ≤ C := by
  let A' : BoundedKernel F := ⟨A.M, A.measurable, C, hc, hb⟩
  have he : operator F A = operator F A' := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (operator_ae F A f).trans (operator_ae F A' f).symm
  rw [he]
  exact operator_le F A'

theorem T_norm (s : ℝ) (hs : |s| ≤ 1) :
    ‖T F (physical r) s‖ ≤ 2 * (FrozenKernel.g r.α * r.κ ^ (r.α-1)) := by
  refine op_bound F (kernel F (physical r).G s)
    (mul_nonneg (by norm_num) (mul_nonneg (FrozenKernel.g_pos r.h1).le
      (Real.rpow_nonneg r.hk.le _))) ?_
  intro x _ y _
  change ‖((FrozenKernel.G r.α r.κ (x-y) + s * FrozenKernel.G r.α r.κ (x+y) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, two_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (FrozenKernel.G_high r.hα r.h1 r.hk _) ((mul_le_of_le_one_left
    (abs_nonneg _) hs).trans (FrozenKernel.G_high r.hα r.h1 r.hk _))

/-- An explicit version of the norm bound in (fr:D)(i). -/
theorem D_norm : ‖D F (physical r)‖ ≤
    5/4 * r.B + D₀ r.α + 2 * (FrozenKernel.g r.α * r.κ ^ (r.α-1)) :=
  (norm_sub_le (mult F (U F (physical r))) (T F (physical r) 1)).trans
    (add_le_add (U_norm F r) (T_norm F r 1 (by norm_num)))

end Gsqg.FrozenProjection
