module

public import Gsqg.ModeDerivative

@[expose] public section

/-!
# Frequency differences on a fixed smooth mode, Lemma 2.6(iv)

The estimate is uniform in the vertical argument. It requires no mixed
frequency and space differentiation. After reflecting the second face
we transfer all vertical derivatives to the same compactly supported
function at both frequencies.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.ModeRowDiff

open Weighted WeightedBlock ModeSmooth FrontGainBounds
open FrozenKernel (G frequencyConstant)

variable {α a k t : ℝ}

/-- Uniform pointwise Lipschitz bound away from zero frequency. -/
theorem kernel_lip (h1 : α < 1) (ha : 0 < a) (hk : a ≤ k) (ht : k ≤ t) (x : ℝ) :
    |G α k x - G α t x| ≤ frequencyConstant α 0 * a ^ (α-2) * (t-k) := by
  have hd (u : ℝ) (hu : u ∈ Icc k t) : DifferentiableAt ℝ (fun y => G α y x) u :=
    (FrozenKernel.G_frequency_deriv h1 (ha.trans_le (hk.trans hu.1)) x).differentiableAt
  have hb (u : ℝ) (hu : u ∈ Icc k t) :
      ‖deriv (fun y => G α y x) u‖ ≤ frequencyConstant α 0 * a ^ (α-2) := by
    obtain ⟨hp,hs⟩ := FrozenKernel.G_frequency_upper h1 (ha.trans_le (hk.trans hu.1)) x
    rw [Real.norm_eq_abs,abs_of_neg (neg_pos.mp hp)]
    exact hs.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha (hk.trans hu.1) (by linarith))
      (FrozenKernel.frequencyConstant_pos h1 _).le)
  have h := (convex_Icc k t).norm_image_sub_le_of_norm_deriv_le hd hb
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht),abs_sub_comm] at h

variable (F : Front) {w : H F} {g : ℝ → ℝ}

theorem extension_compact (s : ℝ) (f : ℝ → ℝ) :
    HasCompactSupport (extension F s f) :=
  (GraphFront.both_compact F).of_isClosed_subset isClosed_closure (extension_support F s f)

theorem extension_regular (s : ℝ) (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ContDiff ℝ n (extension F s g) :=
  extension_smooth F s (fun y hy => ((hg y hy).of_le (by simp)).contDiffWithinAt)

/-- Exact differentiated integral, keeping both reflected branches.
The source is common to all the frequencies under comparison. -/
theorem row_jet (r : Regime) (s : ℝ) (hw : Represents F w g)
    (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (R F (physical r).G s w) x =
      ∫ y, G r.α r.κ (x-y) * iteratedDeriv n (extension F s g) y := by
  have he : R F (physical r).G s w =
      fun z => ∫ y, G r.α r.κ y * extension F s g (z-y) := by
    change R F (physicalKernel r r.hk.le) s w = _
    rw [ModeDerivative.row_eq F r hw r.hk.le s,
      folded_eq F r.hα r.h1 r.hk.le s (n := n)
        (show ContDiffOn ℝ n g (plus F) from fun y hy =>
          ((hg y hy).of_le (by simp)).contDiffWithinAt)]
    exact funext fun z => (convolution_mul_swap (f := G r.α r.κ)
      (g := extension F s g) (μ := volume) (x := z)).symm
  rw [he,source_jet (FrozenKernel.G_continuous r.hα r.h1 r.hk.le).locallyIntegrable
    (extension_regular F s hg n) (extension_compact F s g)]
  exact convolution_mul_swap (f := G r.α r.κ) (g := iteratedDeriv n (extension F s g))
    (μ := volume) (x := x)

/-- Uniform integral estimate for the same continuous compact source. -/
theorem kernel_integral {f : ℝ → ℝ} (hα : 0 < α) (h1 : α < 1)
    (ha : 0 < a) (hk : a ≤ k) (ht : k ≤ t) (hf : Continuous f) (hs : HasCompactSupport f)
    (x : ℝ) :
    |(∫ y, G α k (x-y) * f y) - ∫ y, G α t (x-y) * f y| ≤
      frequencyConstant α 0 * a ^ (α-2) * (∫ y, ‖f y‖) * (t-k) := by
  have hi (u : ℝ) (hu : 0 ≤ u) : Integrable (fun y => G α u (x-y) * f y) :=
    (((FrozenKernel.G_continuous hα h1 hu).comp (continuous_const.sub continuous_id)).mul hf
      ).integrable_of_hasCompactSupport hs.mul_left
  rw [← integral_sub (hi k (ha.le.trans hk)) (hi t (ha.le.trans (hk.trans ht))),
    ← Real.norm_eq_abs,mul_right_comm _ (∫ y, ‖f y‖),← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hf.integrable_of_hasCompactSupport hs).norm.const_mul _) ?_
  filter_upwards with y
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (kernel_lip h1 ha hk ht (x-y)) (norm_nonneg _)

variable (r₀ : Regime)

/-- An explicit Lipschitz bound for the difference of spatial derivatives
at any fixed sign and with the same real mode in both rows. -/
theorem signed_bound (s : ℝ) (hw : Represents F w g)
    (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : Regime, r.α = r₀.α → r₀.κ/2 ≤ r.κ → r.κ ≤ r₀.κ →
      ∀ x : ℝ, |iteratedDeriv n (R F (physical r).G s w) x -
        iteratedDeriv n (R F (physical r₀).G s w) x| ≤ L * (r₀.κ-r.κ) := by
  let f := iteratedDeriv n (extension F s g)
  have hf : Continuous f :=
    (extension_regular F s hg n).continuous_iteratedDeriv n le_rfl
  have hs : HasCompactSupport f := IsCompact.of_isClosed_subset (extension_compact F s g)
    isClosed_closure (support_jet n _)
  let C := frequencyConstant r₀.α 0 * (r₀.κ/2) ^ (r₀.α-2) * ∫ y, ‖f y‖
  refine ⟨max 1 C,lt_max_of_lt_left one_pos,?_⟩
  intro r hr hk ht x
  rw [row_jet F r s hw hg,row_jet F r₀ s hw hg,hr]
  exact (kernel_integral r₀.hα r₀.h1 (half_pos r₀.hk) hk ht hf hs x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr ht))

theorem bound_sub (hw : Represents F w g)
    (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : Regime, r.α = r₀.α → r₀.κ/2 ≤ r.κ → r.κ ≤ r₀.κ →
      ∀ x : ℝ, |iteratedDeriv n (R F (physical r).G 1 w) x -
        iteratedDeriv n (R F (physical r₀).G 1 w) x| ≤ L * (r₀.κ-r.κ) :=
  signed_bound F r₀ 1 hw hg n

/-- Lemma 2.6(iv), the term with the fixed null eigenfunction v₀.
In fact any fixed mode with a smooth quotient works, without a ground
state hypothesis or any restriction on B. -/
theorem uniform (hw : Represents F w g)
    (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : Regime, r.α = r₀.α → r₀.κ/2 ≤ r.κ → r.κ ≤ r₀.κ →
      ∀ x : ℝ, |iteratedDeriv n (fun y => R F (physical r).G 1 w y -
        R F (physical r₀).G 1 w y) x| ≤ L * (r₀.κ-r.κ) := by
  obtain ⟨L,hL,h⟩ := bound_sub F r₀ hw hg n
  have hd (r : Regime) : ContDiff ℝ n (R F (physical r).G 1 w) :=
    (R_gain F r (n := n) hw (fun y hy => (hg y hy).of_le (by simp))
      r.hk.le 1).of_le (by simp)
  refine ⟨L,hL,?_⟩
  intro r hr hk ht x
  rw [iteratedDeriv_fun_sub (hd r).contDiffAt (hd r₀).contDiffAt]
  exact h r hr hk ht x

/-- A single constant works for all spatial derivatives up to n. -/
theorem uniform_upto (hw : Represents F w g)
    (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : Regime, r.α = r₀.α → r₀.κ/2 ≤ r.κ → r.κ ≤ r₀.κ →
      ∀ j ≤ n, ∀ x : ℝ, |iteratedDeriv j (fun y => R F (physical r).G 1 w y -
        R F (physical r₀).G 1 w y) x| ≤ L * (r₀.κ-r.κ) := by
  induction n with
  | zero =>
    obtain ⟨L,hL,h⟩ := uniform F r₀ hw hg 0
    refine ⟨L,hL,?_⟩
    intro r hr hk ht j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h r hr hk ht
  | succ n ih =>
    obtain ⟨L,hL,h⟩ := ih
    obtain ⟨M,_,h'⟩ := uniform F r₀ hw hg (n+1)
    refine ⟨max L M,lt_max_of_lt_left hL,?_⟩
    intro r hr hk ht j hj x
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · exact (h' r hr hk ht x).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (sub_nonneg.mpr ht))
    · exact (h r hr hk ht j (Nat.le_of_lt_succ hj) x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr ht))

end Gsqg.ModeRowDiff
