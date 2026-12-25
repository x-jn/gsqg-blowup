module

public import Gsqg.FrontGain

@[expose] public section

/-!
# Uniform estimates for (fr:gain)

For the derivative of order n+1 the whole-line convolution puts one
derivative on the kernel and only n derivatives on the compact source.
The source on a closed face is multiplied by a smooth weight supported
on that face. This furnishes a global extension even at the two endpoints.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Gsqg.FrontGainBounds

open FrozenKernel FrontGain

variable {f w : ℝ → ℝ} {α k x A B : ℝ} {n : ℕ}

theorem support_jet (n : ℕ) (f : ℝ → ℝ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem source_jet {K : ℝ → ℝ} (hK : LocallyIntegrable K volume)
    (hf : ContDiff ℝ n f) (hs : HasCompactSupport f) :
    iteratedDeriv n (fun x => ∫ y, K y * f (x-y)) =
      fun x => ∫ y, K y * iteratedDeriv n f (x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hf', h₁⟩ := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hf
    rw [iteratedDeriv_succ, ih hf', iteratedDeriv_succ]
    have hc : HasCompactSupport (iteratedDeriv n f) :=
      IsCompact.of_isClosed_subset hs isClosed_closure (support_jet n f)
    exact funext fun x =>
      (hc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK h₁ x).deriv

/-- The derivative identity for Cⁿ data, with no derivative of order n+1
assumed on the input. -/
theorem gain_formula (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k)
    (hf : ContDiff ℝ n f) (hs : HasCompactSupport f) :
    iteratedDeriv (n+1) (fun x => ∫ y, G α k (x-y) * f y) =
      fun x => ∫ y, deriv (G α k) y * iteratedDeriv n f (x-y) := by
  have he : deriv (fun x => ∫ y, G α k (x-y) * f y) =
      fun x => ∫ y, deriv (G α k) y * f (x-y) := by
    funext x
    rw [(convolution_derivative hα h1 hk hf.continuous hs x).deriv]
    exact (convolution_mul_swap (f := deriv (G α k)) (g := f) (μ := volume) (x := x)).symm
  rw [iteratedDeriv_succ', he, source_jet (slope_local hα h1 hk) hf hs]

def gainConstant (α : ℝ) :=
  (1-α) * C α * ∫ y in Icc (-3:ℝ) 3, |y| ^ (-α)

theorem gainConstant_nonneg (hα : 0 < α) (h1 : α < 1) : 0 ≤ gainConstant α :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (C_pos hα h1).le)
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- The support of both faces has diameter less than 3, and the constant
in this estimate is independent of k and of the width. -/
theorem gain_bound (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k)
    (hf : ContDiff ℝ n f) (hs : tsupport f ⊆ Icc (-5/4) (5/4))
    (hb : ∀ y, ‖iteratedDeriv n f y‖ ≤ B) (hx : x ∈ Icc (-5/4) (5/4)) :
    ‖iteratedDeriv (n+1) (fun z => ∫ y, G α k (z-y) * f y) x‖ ≤ gainConstant α * B := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  rw [gain_formula hα h1 hk hf hc]
  have hz (y : ℝ) (hy : y ∉ Icc (-3:ℝ) 3) : deriv (G α k) y * iteratedDeriv n f (x-y) = 0 := by
    apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨h₁,h₂⟩ := hs (support_jet n f h)
    exact hy ⟨by linarith [hx.1], by linarith [hx.2]⟩
  dsimp only
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hi := ((Graph.kernel_majorant h1).const_mul ((1-α)*C α)).mul_const B
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [Measure.ae_ne _ (0:ℝ)] with y hy
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (GraphFront.slope_both hα h1 hk hy).2 (hb (x-y))
      (norm_nonneg _) ((abs_nonneg _).trans (GraphFront.slope_both hα h1 hk hy).2)
  · rw [integral_mul_const, integral_const_mul, gainConstant]

section Extension

variable {s : Set ℝ}

/-- A continuous function supported on s vanishes on the entire closed
exterior, including the boundary. -/
theorem exterior_zero (hw : Continuous w) (hs : tsupport w ⊆ s) :
    EqOn w (fun _ => 0) (closure sᶜ) :=
  EqOn.closure (s := sᶜ)
    (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))) hw continuous_const

/-- Zero extension of the product is smooth to the same order as the
factor on the closed set. The factor itself can have nonzero traces. -/
theorem smooth_product (hc : IsClosed s) (hu : UniqueDiffOn ℝ s)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ s) (hf : ContDiffOn ℝ n f s) :
    ContDiff ℝ n (w * f) := by
  have he (x : ℝ) (hx : x ∈ closure sᶜ) : (w * f) x = 0 := by
    rw [Pi.mul_apply, exterior_zero hw.continuous hs hx, zero_mul]
  induction n generalizing f w with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, ← continuousOn_univ,
      ← show s ∪ closure sᶜ = univ from
        eq_univ_of_forall (fun x => or_iff_not_imp_left.mpr fun h => subset_closure h),
      continuousOn_union_iff_of_isClosed hc isClosed_closure]
    exact ⟨hw.continuous.continuousOn.mul hf.continuousOn, continuousOn_const.congr he⟩
  | succ n ih =>
    have hw' := (contDiff_infty_iff_deriv.mp hw).2
    have hs' : tsupport (deriv w) ⊆ s := tsupport_deriv_subset.trans hs
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    rw [Nat.cast_succ] at hf
    obtain ⟨hd, _, hf'⟩ := (contDiffOn_succ_iff_derivWithin hu).mp hf
    have hd' (x : ℝ) : HasDerivAt (w * f)
        ((deriv w * f + w * derivWithin f s) x) x := by
      by_cases hx : x ∈ s
      · have h := ((hw.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt).mul
          (hd x hx).hasDerivWithinAt
        by_cases ho : s ∈ 𝓝 x
        · exact h.hasDerivAt ho
        have hx' : x ∈ closure sᶜ := by
          rw [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds]
          exact ho
        have he' : HasDerivWithinAt (w * f)
            ((deriv w * f + w * derivWithin f s) x) sᶜ x := by
          simp only [Pi.add_apply, Pi.mul_apply, exterior_zero hw.continuous hs hx',
            exterior_zero hw'.continuous hs' hx', zero_mul, add_zero]
          exact (hasDerivWithinAt_const x sᶜ (0:ℝ)).congr
            (fun y hy => he y (subset_closure hy)) (he x hx')
        exact (h.union he').hasDerivAt (by simp)
      · have hx' : x ∈ closure sᶜ := subset_closure hx
        simp only [Pi.add_apply, Pi.mul_apply, exterior_zero hw.continuous hs hx',
          exterior_zero hw'.continuous hs' hx', zero_mul, add_zero]
        exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
          (by filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy using he y (subset_closure hy))
    refine ⟨fun x => (hd' x).differentiableAt, by simp, ?_⟩
    rw [show deriv (w * f) = deriv w * f + w * derivWithin f s from
      funext fun x => (hd' x).deriv]
    have he' (x : ℝ) (hx : x ∈ closure sᶜ) : (deriv w * f) x = 0 := by
      rw [Pi.mul_apply, exterior_zero hw'.continuous hs' hx, zero_mul]
    have he'' (x : ℝ) (hx : x ∈ closure sᶜ) : (w * derivWithin f s) x = 0 := by
      rw [Pi.mul_apply, exterior_zero hw.continuous hs hx, zero_mul]
    exact (ih hw' hs' (hf.of_le (by simp)) he').add (ih hw hs hf' he'')

theorem product_bound (hc : IsClosed s) (hu : UniqueDiffOn ℝ s)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ s) (hf : ContDiffOn ℝ n f s)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hwj : ∀ j ≤ n, ∀ y ∈ s, ‖iteratedDeriv j w y‖ ≤ A)
    (hfj : ∀ j ≤ n, ∀ y ∈ s, ‖iteratedDerivWithin j f s y‖ ≤ B) (y : ℝ) :
    ‖iteratedDeriv n (w*f) y‖ ≤ 2^n * A * B := by
  by_cases hy : y ∈ s
  · have hwi (i : ℕ) : ContDiff ℝ i w := hw.of_le (by simp)
    rw [← iteratedDerivWithin_eq_iteratedDeriv hu (smooth_product hc hu hw hs hf).contDiffAt hy,
      iteratedDerivWithin_mul hy hu ((hwi n).contDiffOn y hy) (hf y hy)]
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * A * B := by
        refine norm_sum_le_of_le _ fun j hj => ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hwi j).contDiffAt hy,
          norm_mul, norm_mul, Real.norm_natCast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (hwj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) y hy) (by positivity))
          (hfj (n-j) (Nat.sub_le _ _) y hy) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        rfl
  · have ht : tsupport (w*f) ⊆ s := tsupport_mul_subset_left.trans hs
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (ht (support_jet n (w*f) h))), norm_zero]
    positivity

end Extension

open Weighted (Front plus)

variable (F : Front)

/-- Positive face of the squared eigenfunction weight. -/
def bump (y : ℝ) := if 0 < y then F.φ y ^ 2 else 0

theorem bump_smooth : ContDiff ℝ ∞ (bump F) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : 0 < y
  · refine (F.smooth.pow 2).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp [bump, show 0 < z from hz]
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ((le_of_not_gt h).trans_lt (Weighted.left_pos F))] with z hz
    by_cases hp : 0 < z
    · have hφ := F.vanishes z (by
        rw [abs_of_pos hp]
        exact fun h' => (not_le.mpr (show z < 1 - F.ε from hz)) h'.1)
      simp [bump, hφ]
    · simp [bump, hp]

theorem bump_support : tsupport (bump F) ⊆ plus F := by
  refine closure_minimal (fun z hz => by_contra fun h => hz ?_) isClosed_Icc
  by_cases hp : 0 < z
  · have hφ := F.vanishes z (by rwa [abs_of_pos hp])
    simp [bump, hφ]
  · simp [bump, hp]

theorem bump_bound (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j ≤ n, ∀ y ∈ plus F, ‖iteratedDeriv j (bump F) y‖ ≤ A := by
  have h (j : ℕ) := (show IsCompact (plus F) from isCompact_Icc).exists_bound_of_continuousOn
    ((bump_smooth F).continuous_iteratedDeriv (m := j) (by simp)).continuousOn
  induction n with
  | zero =>
    obtain ⟨A,hA⟩ := h 0
    refine ⟨max 0 A, le_max_left _ _, fun j hj y hy => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact (hA y hy).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨D,hD⟩ := h (n+1)
    refine ⟨max A D, ha.trans (le_max_left _ _), fun j hj y hy => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (hD y hy).trans (le_max_right _ _)
    · exact (hA j (Nat.le_of_lt_succ hj) y hy).trans (le_max_left _ _)

/-- The even (σ = 1) and odd (σ = -1) compact extensions used in Lemma 2.6. -/
def extension (σ : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  (bump F * f) y + σ * (bump F * f) (-y)

theorem extension_support (σ : ℝ) (f : ℝ → ℝ) :
    tsupport (extension F σ f) ⊆ Weighted.both F := by
  refine closure_minimal (fun z hz => by_contra fun h => hz ?_) (GraphFront.both_compact F).isClosed
  have ht : tsupport (bump F * f) ⊆ plus F := tsupport_mul_subset_left.trans (bump_support F)
  have hp : z ∉ tsupport (bump F * f) := fun hj => h (Or.inl (ht hj))
  have hn : -z ∉ tsupport (bump F * f) := fun hj => h (Or.inr (ht hj))
  rw [extension, image_eq_zero_of_notMem_tsupport hp, image_eq_zero_of_notMem_tsupport hn,
    mul_zero, add_zero]

theorem branch_smooth (hf : ContDiffOn ℝ n f (plus F)) : ContDiff ℝ n (bump F * f) :=
  smooth_product isClosed_Icc (uniqueDiffOn_Icc (Weighted.left_lt_right F))
    (bump_smooth F) (bump_support F) hf

theorem extension_smooth (σ : ℝ) (hf : ContDiffOn ℝ n f (plus F)) :
    ContDiff ℝ n (extension F σ f) := by
  have hd := branch_smooth F hf
  exact hd.add (contDiff_const.mul (hd.comp contDiff_id.neg))

theorem extension_bound {σ : ℝ} (hσ : |σ| ≤ 1) (hf : ContDiffOn ℝ n f (plus F))
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hwj : ∀ j ≤ n, ∀ y ∈ plus F, ‖iteratedDeriv j (bump F) y‖ ≤ A)
    (hfj : ∀ j ≤ n, ∀ y ∈ plus F, ‖iteratedDerivWithin j f (plus F) y‖ ≤ B) (y : ℝ) :
    ‖iteratedDeriv n (extension F σ f) y‖ ≤ 2 * (2^n * A * B) := by
  have hp := product_bound isClosed_Icc (uniqueDiffOn_Icc (Weighted.left_lt_right F))
    (bump_smooth F) (bump_support F) hf ha hb hwj hfj
  have hd := branch_smooth F hf
  have hd' : ContDiff ℝ n (fun z => σ * (bump F * f) (-z)) :=
    contDiff_const.mul (hd.comp contDiff_id.neg)
  unfold extension
  rw [iteratedDeriv_fun_add hd.contDiffAt hd'.contDiffAt, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (hp y) ?_)
  rw [iteratedDeriv_const_mul_field σ (fun z => (bump F * f) (-z)), iteratedDeriv_comp_neg,
    norm_mul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hσ).trans (hp (-y))

/-- Signed integral on the positive face, with the same kernel as G⁺ or G⁻. -/
def folded (α k σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y in plus F, (G α k (x-y) + σ * G α k (x+y)) * F.φ y ^ 2 * f y

theorem folded_eq (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k) (σ : ℝ)
    (hf : ContDiffOn ℝ n f (plus F)) :
    folded F α k σ f = fun x => ∫ y, G α k (x-y) * extension F σ f y := by
  funext x
  let p := bump F * f
  have hp : Continuous p := (branch_smooth F hf).continuous
  have ht : tsupport p ⊆ plus F := tsupport_mul_subset_left.trans (bump_support F)
  have hc : HasCompactSupport p := isCompact_Icc.of_isClosed_subset isClosed_closure ht
  let g : ℝ → ℝ := fun y => G α k (x-y) * p y
  let u : ℝ → ℝ := fun y => σ * G α k (x+y) * p y
  have hg : Integrable g :=
    (((G_continuous hα h1 hk).comp (continuous_const.sub continuous_id)).mul hp
      ).integrable_of_hasCompactSupport hc.mul_left
  have hu : Integrable u :=
    ((continuous_const.mul ((G_continuous hα h1 hk).comp (continuous_const.add continuous_id))).mul hp
      ).integrable_of_hasCompactSupport hc.mul_left
  have hz (y : ℝ) (hy : y ∉ plus F) : g y + u y = 0 := by
    have hy' : p y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (ht h))
    simp [g, u, hy']
  calc
    _ = ∫ y, g y + u y := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      refine setIntegral_congr_fun measurableSet_Icc ?_
      intro y hy
      simp only [g, u, p, Pi.mul_apply, bump, ite_eq_left ((Weighted.left_pos F).trans_le hy.1)]
      ring
    _ = ∫ y, g y + u (-y) := by
      rw [integral_add hg hu, integral_add hg hu.comp_neg, integral_neg_eq_self]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [g, u, p, extension, ← sub_eq_add_neg]
      ring

theorem folded_smooth (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ k) (σ : ℝ)
    (hf : ContDiffOn ℝ n f (plus F)) : ContDiff ℝ (n+1 : ℕ) (folded F α k σ f) := by
  rw [folded_eq F hα h1 hk σ hf]
  exact gain hα h1 hk (extension_smooth F σ hf)
    ((GraphFront.both_compact F).of_isClosed_subset isClosed_closure (extension_support F σ f))

/-- Estimate (fr:gain) with derivative order n+1. The constant depends only
on the fixed front, α, and n. B is any common bound for all the derivatives
of the input up to order n, taken within the closed positive face. -/
theorem fr_gain (hα : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℝ, 0 ≤ k → ∀ σ : ℝ, |σ| ≤ 1 →
      ∀ f : ℝ → ℝ, ContDiffOn ℝ n f (plus F) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ n, ∀ y ∈ plus F, ‖iteratedDerivWithin j f (plus F) y‖ ≤ B) →
      ∀ x ∈ plus F, ‖iteratedDeriv (n+1) (folded F α k σ f) x‖ ≤ D * B := by
  obtain ⟨A,ha,hA⟩ := bump_bound F n
  have h₀ := gainConstant_nonneg hα h1
  refine ⟨gainConstant α * (2 * (2^n * A)) + 1, by positivity, ?_⟩
  intro k hk σ hσ f hf B hb hB x hx
  rw [folded_eq F hα h1 hk σ hf]
  have hs := (extension_support F σ f).trans (GraphFront.both_small F)
  have hx' := GraphFront.both_small F (show x ∈ Weighted.both F from Or.inl hx)
  refine (gain_bound hα h1 hk (extension_smooth F σ hf) hs
    (extension_bound F hσ hf ha hb hA hB) hx').trans ?_
  linarith

end Gsqg.FrontGainBounds
