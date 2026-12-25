module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Outer comparison, the Volterra iteration

Lemma 6.21 (`ou:C3`) estimates a finite chain of nonlocal
errors on shrinking rectangles. Starting from the scalar inequality
`ou:Arec`, one can bound all errors at once by exponential supersolutions.
The cutoff in the exponent handles nonintegral values of the error scale.
-/

open MeasureTheory Real Set

namespace Gsqg.Recurrence

/-- A unit increment in the index increases the penalty by at most two. -/
theorem penalty_step (M : ℝ) (i : ℕ) :
    2 * min (↑(i + 1) : ℝ) M ≤ 2 * min (i : ℝ) M + 2 := by
  push_cast
  rcases le_total (i : ℝ) M with h | h
  · rw [min_eq_left h]
    linarith [min_le_left ((i : ℝ) + 1) M]
  · rw [min_eq_right h]
    linarith [min_le_right ((i : ℝ) + 1) M]

/-- A single step of the comparison. The derivative of the new barrier
dominates the previous barrier multiplied by the Volterra coefficient. -/
theorem step {f : ℝ → ℝ} {t Λ b p q M : ℝ}
    (ht : 0 ≤ t) (hΛ : 0 ≤ Λ) (hb : b = exp 2 * Λ)
    (hpq : q ≤ p + 2) (hq : q ≤ 2 * M)
    (hint : IntervalIntegrable f volume 0 t)
    (hf : ∀ u ∈ Icc 0 t, f u ≤ exp (b * u - p)) :
    exp (-2 * M) + Λ * (∫ u in (0 : ℝ)..t, f u) ≤ exp (b * t - q) := by
  let B := fun u : ℝ => exp (b * u - q)
  have hd (u : ℝ) : HasDerivAt B (B u * b) u := by
    have hlin : HasDerivAt (fun s : ℝ => b * s) b u := by
      simpa using (hasDerivAt_id' u).const_mul b
    exact (hlin.sub_const q).exp
  have hB : IntervalIntegrable (fun u => B u * b) volume 0 t :=
    ((continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).mul
      continuous_const).intervalIntegrable _ _
  have hmono : (∫ u in (0 : ℝ)..t, Λ * f u) ≤ ∫ u in (0 : ℝ)..t, B u * b := by
    refine intervalIntegral.integral_mono_on ht (hint.const_mul Λ) hB ?_
    intro u hu
    calc
      Λ * f u ≤ Λ * exp (b * u - p) := mul_le_mul_of_nonneg_left (hf u hu) hΛ
      _ ≤ Λ * exp (b * u - q + 2) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hΛ
      _ = B u * b := by
        rw [exp_add]
        dsimp [B]
        conv_rhs => arg 2; rw [hb]
        ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hB] at hmono
  have hzero : exp (-2 * M) ≤ B 0 := exp_le_exp.mpr (by linarith)
  change _ ≤ B t
  exact (add_le_add hzero hmono).trans_eq (by ring)

/-- Exponential barriers for a finite chain of Volterra inequalities
`ou:Arec`. Only earlier errors must be time integrable. -/
theorem volterra {A : ℕ → ℝ → ℝ} {n : ℕ} {Λ T M : ℝ}
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hint : ∀ i < n, IntervalIntegrable (A i) volume 0 T)
    (hzero : ∀ t ∈ Icc 0 T, A 0 t ≤ 1)
    (hstep : ∀ i < n, ∀ t ∈ Icc 0 T,
      A (i + 1) t ≤ exp (-2 * M) + Λ * (∫ u in (0 : ℝ)..t, A i u)) :
    ∀ i ≤ n, ∀ t ∈ Icc 0 T, A i t ≤ exp (exp 2 * Λ * t - 2 * min (i : ℝ) M) := by
  intro i hi
  induction i with
  | zero =>
    intro t ht
    refine (hzero t ht).trans ?_
    rw [Nat.cast_zero, min_eq_left hM, mul_zero, sub_zero, one_le_exp_iff]
    exact mul_nonneg (mul_nonneg (exp_pos _).le hΛ) ht.1
  | succ i ih =>
    intro t ht
    have hi' : i < n := hi
    have hin : IntervalIntegrable (A i) volume 0 t := by
      refine (hint i hi').mono_set ?_
      rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc_right ht.2
    refine (hstep i hi' t ht).trans (step ht.1 hΛ rfl (penalty_step M i)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hin ?_)
    exact fun u hu => ih hi'.le u ⟨hu.1, hu.2.trans ht.2⟩

/-- Once the chain has at least `M` steps and the rescaled horizon fits into
`M`, the remaining error is at most `exp (-M)` as in Lemma 6.21. -/
theorem final_error {A : ℕ → ℝ → ℝ} {n : ℕ} {Λ T M : ℝ}
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hn : M ≤ n) (hT : exp 2 * Λ * T ≤ M)
    (hint : ∀ i < n, IntervalIntegrable (A i) volume 0 T)
    (hzero : ∀ t ∈ Icc 0 T, A 0 t ≤ 1)
    (hstep : ∀ i < n, ∀ t ∈ Icc 0 T,
      A (i + 1) t ≤ exp (-2 * M) + Λ * (∫ u in (0 : ℝ)..t, A i u))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    A n t ≤ exp (-M) := by
  refine (volterra hΛ hM hint hzero hstep n le_rfl t ht).trans (exp_le_exp.mpr ?_)
  rw [min_eq_right hn]
  linarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (exp_pos 2).le hΛ)]

/-- Exponents from `ou:scales` with `C_M = C_W + 6`.
The argument does not depend on how large `C_W` is. -/
theorem horizon {T Q : ℝ} (C_W : ℝ) (hQ : exp 1 ≤ Q) (hT : T ≤ Q) :
    exp 2 * Q ^ (C_W + 3) * T ≤ Q ^ (C_W + 6) := by
  have hpos := (exp_pos _).trans_le hQ
  calc
    _ ≤ exp 2 * Q ^ (C_W + 3) * Q :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ Q ^ (2 : ℕ) * Q ^ (C_W + 3) * Q := by
      have he : exp 2 ≤ Q ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add, sq]
        exact mul_self_le_mul_self (exp_pos _).le hQ
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
        (Real.rpow_nonneg hpos.le _)) hpos.le
    _ = _ := by
      conv_rhs =>
        rw [show C_W + 6 = 2 + (C_W + 3) + 1 by ring, Real.rpow_add hpos,
          Real.rpow_one, Real.rpow_add hpos, Real.rpow_two]

/-- Absorption of the two transport constants in `ou:Arec`. The factor
`2 / γ` from the crossing argument is part of the fixed constant `cₘ`.
The hypothesis `hc` uses the gap `3 - 25/9 = 2/9` in `ou:H`. -/
theorem coefficient {Q H C_W ε cₑ cₘ : ℝ} {n : ℕ}
    (hQ : 1 ≤ Q) (hW : 0 ≤ C_W) (hH : 0 ≤ H) (hHQ : H ≤ Q ^ (25 / 9 : ℝ))
    (hcₘ : 0 ≤ cₘ) (hc : cₑ + cₘ ≤ Q ^ (2 / 9 : ℝ)) (hn : ε * n ≤ 1) :
    cₑ * H * Q ^ C_W + ε * (n * cₘ * H) ≤ Q ^ (C_W + 3) := by
  have hpos : 0 < Q := zero_lt_one.trans_le hQ
  calc
    _ = cₑ * H * Q ^ C_W + cₘ * H * (ε * n) := by ring
    _ ≤ cₑ * H * Q ^ C_W + cₘ * H * Q ^ C_W := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (hn.trans (Real.one_le_rpow hQ hW)) (mul_nonneg hcₘ hH)) _
    _ = ((cₑ + cₘ) * H) * Q ^ C_W := by ring
    _ ≤ (Q ^ (2 / 9 : ℝ) * Q ^ (25 / 9 : ℝ)) * Q ^ C_W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hc hHQ hH (rpow_nonneg hpos.le _)) (rpow_nonneg hpos.le _)
    _ = _ := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
        show (2 : ℝ) / 9 + 25 / 9 + C_W = C_W + 3 by ring]

/-- The scalar conclusion of `ou:C3` from the two transport estimates for
`E` (the strip error) and `m` (escaping mass). Take `M = Q^(C_W + 6)` and
`n = ⌈M⌉₊`. The escaping mass at the threshold `2γ` is bounded above by
`m n t` because the last moving threshold is at most `7γ/4`. -/
theorem comparison {E m : ℕ → ℝ → ℝ} {n : ℕ}
    {T Q M H C_W ε cₑ cₘ : ℝ}
    (hQ : exp 1 ≤ Q) (hT : T ≤ Q) (hW : 0 ≤ C_W)
    (hM : M = Q ^ (C_W + 6)) (hn : n = ⌈M⌉₊)
    (hH : 0 ≤ H) (hHQ : H ≤ Q ^ (25 / 9 : ℝ))
    (hcₘ : 0 ≤ cₘ) (hc : cₑ + cₘ ≤ Q ^ (2 / 9 : ℝ))
    (hε : 0 ≤ ε) (hεn : ε * n ≤ 1)
    (hE0 : ∀ i ≤ n, ∀ t ∈ Icc 0 T, 0 ≤ E i t)
    (hm0 : ∀ i ≤ n, ∀ t ∈ Icc 0 T, 0 ≤ m i t)
    (hint : ∀ i < n, IntervalIntegrable (fun u => E i u + ε * m i u) volume 0 T)
    (hzero : ∀ t ∈ Icc 0 T, E 0 t + ε * m 0 t ≤ 1)
    (hE : ∀ i < n, ∀ t ∈ Icc 0 T, E (i + 1) t ≤ exp (-2 * M) +
      cₑ * H * Q ^ C_W * ∫ u in (0 : ℝ)..t, E i u + ε * m i u)
    (hm : ∀ i < n, ∀ t ∈ Icc 0 T, m (i + 1) t ≤
      n * cₘ * H * ∫ u in (0 : ℝ)..t, E i u + ε * m i u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    E n t ≤ exp (-M) ∧ ε * m n t ≤ exp (-M) := by
  have hq1 : 1 ≤ Q := (Real.one_le_exp zero_le_one).trans hQ
  have hq0 := zero_le_one.trans hq1
  have hmn : M ≤ (n : ℝ) := by rw [hn]; exact Nat.le_ceil M
  have hM0 : 0 ≤ M := hM ▸ Real.rpow_nonneg hq0 _
  have hscale : exp 2 * Q ^ (C_W + 3) * T ≤ M := by
    rw [hM]
    exact horizon C_W hQ hT
  have hbound : E n t + ε * m n t ≤ exp (-M) := by
    refine final_error (A := fun i u => E i u + ε * m i u)
      (Real.rpow_nonneg hq0 _) hM0 hmn hscale hint hzero ?_ ht
    intro i hi s hs
    let I := ∫ u in (0 : ℝ)..s, E i u + ε * m i u
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg hs.1 (fun u hu => by
      have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hs.2⟩
      exact add_nonneg (hE0 i hi.le u hu') (mul_nonneg hε (hm0 i hi.le u hu')))
    refine (add_le_add (hE i hi s hs) (mul_le_mul_of_nonneg_left (hm i hi s hs) hε)).trans ?_
    calc
      exp (-2 * M) + cₑ * H * Q ^ C_W * I + ε * (n * cₘ * H * I)
          = exp (-2 * M) + (cₑ * H * Q ^ C_W + ε * (n * cₘ * H)) * I := by ring
      _ ≤ exp (-2 * M) + Q ^ (C_W + 3) * I := add_le_add_right
        (mul_le_mul_of_nonneg_right (coefficient hq1 hW hH hHQ hcₘ hc hεn) hI) _
  exact ⟨(le_add_of_nonneg_right (mul_nonneg hε (hm0 n le_rfl t ht))).trans hbound,
    (le_add_of_nonneg_left (hE0 n le_rfl t ht)).trans hbound⟩

/-- First hitting time on a compact interval, used for the mass estimate
in `ou:C3`. No time differentiability of the level function is needed. -/
theorem first_hit {y : ℝ → ℝ} {t r : ℝ} (ht : 0 ≤ t)
    (hy : ContinuousOn y (Icc 0 t)) (h0 : y 0 ≤ r) (ht' : r ≤ y t) :
    ∃ u ∈ Icc 0 t, y u = r ∧ ∀ s ∈ Icc 0 u, y s ≤ r := by
  have hc : IsCompact (Icc 0 t ∩ y ⁻¹' {r}) :=
    isCompact_Icc.of_isClosed_subset
      (hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht hy (show r ∈ Icc (y 0) (y t) from ⟨h0, ht'⟩)
  obtain ⟨u, ⟨hu, hur⟩, hu'⟩ := hc.exists_isLeast ⟨s, hs, hsr⟩
  change y u = r at hur
  refine ⟨u, hu, hur, ?_⟩
  intro x hx
  by_contra! hx'
  have hxt := hx.2.trans hu.2
  obtain ⟨w, hw, hwr⟩ := intermediate_value_Icc hx.1 (hy.mono (Icc_subset_Icc_right hxt))
    (show r ∈ Icc (y 0) (y x) from ⟨h0, hx'.le⟩)
  have huw : u ≤ w := hu' ⟨⟨hw.1, hw.2.trans hxt⟩, hwr⟩
  exact hx'.ne (hwr.symm.trans (congrArg y (le_antisymm hw.2 (hx.2.trans huw))))

/-- Cost of vertical escape in `ou:C3`. Take
`g(u) = |G(u, ζ(u))| 1_{|Y(u)| ≤ 1/2}`, `v(u) = V₂(u, ζ(u))` and `r = 1/2`.
One may stop at the first visit to the *final* threshold `b + ∫₀ᵗ f`,
which avoids differentiating either a running maximum or an absolute value.
The bound on velocity is needed only while the particle is in the band. -/
theorem crossing_cost {Y v f g : ℝ → ℝ} {a b r t : ℝ} (ht : 0 ≤ t)
    (hy : ContinuousOn Y (Icc 0 t))
    (hv : ∀ s ∈ Ioo 0 t, HasDerivAt Y (v s) s)
    (iv : IntervalIntegrable v volume 0 t)
    (ifin : IntervalIntegrable f volume 0 t)
    (ig : IntervalIntegrable g volume 0 t)
    (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s)
    (hg : ∀ s ∈ Icc 0 t, 0 ≤ g s)
    (hbound : ∀ s ∈ Icc 0 t, |Y s| ≤ r → |v s| ≤ f s + g s)
    (hy0 : |Y 0| ≤ a) (hab : a ≤ b)
    (hbr : b + (∫ s in (0 : ℝ)..t, f s) ≤ r)
    (hyt : b + (∫ s in (0 : ℝ)..t, f s) ≤ |Y t|) :
    b - a ≤ ∫ s in (0 : ℝ)..t, g s := by
  have hstart := (hy0.trans hab).trans
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg (μ := volume) ht hf))
  obtain ⟨u, hu, hur, hband⟩ := first_hit ht hy.abs hstart hyt
  have hsub : uIcc 0 u ⊆ uIcc 0 t := by
    rw [uIcc_of_le hu.1, uIcc_of_le ht]
    exact Icc_subset_Icc_right hu.2
  have hseg := iv.mono_set hsub
  have hftc : (∫ s in (0 : ℝ)..u, v s) = Y u - Y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
      (hy.mono (Icc_subset_Icc_right hu.2))
      (fun s hs => hv s ⟨hs.1, hs.2.trans_le hu.2⟩) hseg
  have hcost : |Y u| - |Y 0| ≤
      (∫ s in (0 : ℝ)..t, f s) + ∫ s in (0 : ℝ)..t, g s := by
    calc
      _ ≤ |Y u - Y 0| := abs_sub_abs_le_abs_sub _ _
      _ = |∫ s in (0 : ℝ)..u, v s| := by rw [hftc]
      _ ≤ ∫ s in (0 : ℝ)..u, |v s| := intervalIntegral.abs_integral_le_integral_abs hu.1
      _ ≤ ∫ s in (0 : ℝ)..u, f s + g s :=
        intervalIntegral.integral_mono_on hu.1 hseg.abs ((ifin.add ig).mono_set hsub)
          (fun s hs => hbound s ⟨hs.1, hs.2.trans hu.2⟩ ((hband s hs).trans hbr))
      _ ≤ ∫ s in (0 : ℝ)..t, f s + g s := by
        refine intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 ?_ (ifin.add ig)
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ ?_)
        exact fun s hs => add_nonneg (hf s (Ioc_subset_Icc_self hs)) (hg s (Ioc_subset_Icc_self hs))
      _ = _ := intervalIntegral.integral_add ifin ig
  rw [hur] at hcost
  linarith only [hcost, hy0]

/-- Integrate a trajectory estimate over the physical terminal rectangle in
`ou:C3`. Here `μ` is its finite area measure and `g x u` is the localized
velocity error at time `u` along the backward trajectory from `x`.
The hypothesis `hflux` is the spatial bound `ou:L1` after changing variables
by the common flow. The hypothesis `hcost` includes both the affine error
bound for the scalar and the homogeneous bound for escaping mass. -/
theorem transport_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ → ℝ} {q : X → ℝ} {A : ℝ → ℝ} {t c W K : ℝ}
    (ht : 0 ≤ t) (hW : 0 ≤ W) (hq : Integrable q μ)
    (hg : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Ioc 0 t))))
    (hA : IntervalIntegrable A volume 0 t)
    (hcost : ∀ᵐ x ∂μ, q x ≤ c + W * (∫ u in (0 : ℝ)..t, g x u))
    (hflux : ∀ u ∈ Icc 0 t, (∫ x, g x u ∂μ) ≤ K * A u) :
    (∫ x, q x ∂μ) ≤ μ.real univ * c + W * (K * (∫ u in (0 : ℝ)..t, A u)) := by
  have hright : IntervalIntegrable (fun u => ∫ x, g x u ∂μ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hg.integral_prod_right
  have hmono := intervalIntegral.integral_mono_on ht hright (hA.const_mul K) hflux
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht] at hmono
  have hleft : Integrable (fun x => ∫ u in Ioc 0 t, g x u) μ := hg.integral_prod_left
  simp_rw [intervalIntegral.integral_of_le ht] at hcost
  refine (integral_mono_ae hq ((integrable_const c).add (hleft.const_mul W)) hcost).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const c) (hleft.const_mul W), integral_const, smul_eq_mul,
    integral_const_mul, integral_integral_swap hg]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hmono hW) _

/-- Absolute error growth along a trajectory within a single smooth
piece of the transported profile. No derivative condition at the endpoints
of the piece is imposed. -/
theorem segment_error {q d g : ℝ → ℝ} {a b c W : ℝ}
    (hab : a ≤ b) (hq : ContinuousOn q (Icc a b))
    (hd : ∀ u ∈ Ioo a b, HasDerivAt q (d u) u)
    (id' : IntervalIntegrable d volume a b)
    (ig : IntervalIntegrable g volume a b)
    (hbound : ∀ u ∈ Ioo a b, |d u| ≤ c + W * g u) :
    |q b| - |q a| ≤ (b - a) * c + W * (∫ u in a..b, g u) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hq hd id'
  calc
    _ ≤ |q b - q a| := abs_sub_abs_le_abs_sub _ _
    _ = |∫ u in a..b, d u| := by rw [hftc]
    _ ≤ ∫ u in a..b, |d u| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ u in a..b, c + W * g u :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab id'.abs
        (intervalIntegrable_const.add (ig.const_mul W)) hbound
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (ig.const_mul W),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]

/-- Characteristic error estimate in the proof of `ou:C3`.
Take `q = q̂ - W` along a characteristic, `s` the joining time truncated to
`[0,t]`, `c = exp (-2 M)`, and the coefficient `W` here equal to `Q^C_W`.
This form allows distinct time derivatives on the two sides of the join. -/
theorem strip_cost {q d g : ℝ → ℝ} {s t c W : ℝ}
    (hs : s ∈ Icc 0 t) (hq : ContinuousOn q (Icc 0 t))
    (hd : ∀ u ∈ Ioo 0 t, u ≠ s → HasDerivAt q (d u) u)
    (id' : IntervalIntegrable d volume 0 t)
    (ig : IntervalIntegrable g volume 0 t)
    (hbound : ∀ u ∈ Ioo 0 t, u ≠ s → |d u| ≤ c + W * g u)
    (hzero : |q 0| ≤ c) :
    |q t| ≤ (1 + t) * c + W * (∫ u in (0 : ℝ)..t, g u) := by
  have ht := hs.1.trans hs.2
  have isub₁ : uIcc 0 s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.1, uIcc_of_le ht]
    exact Icc_subset_Icc_right hs.2
  have isub₂ : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.2, uIcc_of_le ht]
    exact Icc_subset_Icc_left hs.1
  have h₁ := segment_error hs.1 (hq.mono (Icc_subset_Icc_right hs.2))
    (fun u hu => hd u ⟨hu.1, hu.2.trans_le hs.2⟩ hu.2.ne)
    (id'.mono_set isub₁) (ig.mono_set isub₁)
    (fun u hu => hbound u ⟨hu.1, hu.2.trans_le hs.2⟩ hu.2.ne)
  have h₂ := segment_error hs.2 (hq.mono (Icc_subset_Icc_left hs.1))
    (fun u hu => hd u ⟨hs.1.trans_lt hu.1, hu.2⟩ hu.1.ne')
    (id'.mono_set isub₂) (ig.mono_set isub₂)
    (fun u hu => hbound u ⟨hs.1.trans_lt hu.1, hu.2⟩ hu.1.ne')
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ig.mono_set isub₁) (ig.mono_set isub₂)]
  linarith only [h₁, h₂, hzero]

/-- The Fubini estimate in `ou:L1`. Use the area measures on the enlarged
and on the previous rectangles for `μ` and `τ`, respectively. Here `K` is
the absolute kernel restricted to the vertical observation band and `q`
combines the nonnegative strip error and escaping mass. A uniform bound on
the column integrals suffices to obtain absolute integrability on the
product, so no extra Fubini hypothesis is required. -/
theorem kernel_flux {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {τ : Measure Y} [SFinite μ] [SFinite τ]
    {K : X → Y → ℝ} {g : X → E} {q : Y → ℝ} {C ν : ℝ}
    (hν : 0 ≤ ν) (hg : AEStronglyMeasurable g μ)
    (hq : Integrable q τ) (hq₀ : ∀ y, 0 ≤ q y)
    (hm : AEStronglyMeasurable (fun z : Y × X => K z.2 z.1 * q z.1) (τ.prod μ))
    (hK₀ : ∀ x y, 0 ≤ K x y)
    (hK : ∀ᵐ y ∂τ, Integrable (fun x => K x y) μ ∧ (∫ x, K x y ∂μ) ≤ C)
    (hdom : ∀ᵐ x ∂μ, ‖g x‖ ≤ ν * (∫ y, K x y * q y ∂τ)) :
    Integrable g μ ∧ (∫ x, ‖g x‖ ∂μ) ≤ ν * C * (∫ y, q y ∂τ) := by
  let L := fun (y : Y) (x : X) => K x y * q y
  have hcol : ∀ᵐ y ∂τ, (∫ x, L y x ∂μ) ≤ C * q y := by
    filter_upwards [hK] with y hy
    dsimp [L]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hy.2 (hq₀ y)
  have hL : Integrable (Function.uncurry L) (τ.prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
    · filter_upwards [hK] with y hy
      exact hy.1.mul_const (q y)
    · refine (hq.const_mul C).mono' hm.norm.integral_prod_right' ?_
      filter_upwards [hcol] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK₀ _ _) (hq₀ _))]
      exact hy
  have hrow : Integrable (fun x => ν * ∫ y, L y x ∂τ) μ := hL.integral_prod_right.const_mul ν
  have hi := hrow.mono' hg hdom
  refine ⟨hi, (integral_mono_ae hi.norm hrow hdom).trans ?_⟩
  have hb := integral_mono_ae hL.integral_prod_left (hq.const_mul C) hcol
  rw [integral_const_mul] at hb
  rw [integral_const_mul, ← integral_integral_swap hL, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hν

/-- Integrating the characteristic strip estimate gives the first
recurrence in `comparison`. The physical terminal measure is `μ`, the
previous combined error is `A`, and `harea` is the area budget. -/
theorem strip_transport {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q d g : X → ℝ → ℝ} {A : ℝ → ℝ} {s t T Q M C_W cₑ H : ℝ}
    (hs : s ∈ Icc 0 t) (ht : t ≤ T) (hQ : 0 ≤ Q)
    (harea : μ.real univ * (1 + T) ≤ 1)
    (hq : Integrable (fun x => q x t) μ)
    (hg : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Ioc 0 t))))
    (hA : IntervalIntegrable A volume 0 t)
    (hflux : ∀ u ∈ Icc 0 t, (∫ x, g x u ∂μ) ≤ cₑ * H * A u)
    (hpath : ∀ᵐ x ∂μ,
      ContinuousOn (q x) (Icc 0 t) ∧
      (∀ u ∈ Ioo 0 t, u ≠ s → HasDerivAt (q x) (d x u) u) ∧
      IntervalIntegrable (d x) volume 0 t ∧
      (∀ u ∈ Ioo 0 t, u ≠ s → |d x u| ≤ exp (-2 * M) + Q ^ C_W * g x u) ∧
      |q x 0| ≤ exp (-2 * M)) :
    (∫ x, |q x t| ∂μ) ≤
      exp (-2 * M) + cₑ * H * Q ^ C_W * (∫ u in (0 : ℝ)..t, A u) := by
  have ht₀ := hs.1.trans hs.2
  have hcost : ∀ᵐ x ∂μ, |q x t| ≤
      (1 + t) * exp (-2 * M) + Q ^ C_W * (∫ u in (0 : ℝ)..t, g x u) := by
    filter_upwards [hpath, hg.prod_right_ae] with x hx hxg
    obtain ⟨hcont, hd, id', hbound, hzero⟩ := hx
    exact strip_cost hs hcont hd id'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀).mpr hxg) hbound hzero
  have hra : μ.real univ * (1 + t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right ht 1) measureReal_nonneg).trans harea
  refine (transport_integral ht₀ (rpow_nonneg hQ _) hq.abs hg hA hcost hflux).trans ?_
  apply add_le_add
  · rw [← mul_assoc]
    exact mul_le_of_le_one_left (exp_pos _).le hra
  · exact le_of_eq (by ring)

/-- Along a trajectory with nonzero escaping mass the gap is `γ/(2n)`.
This estimate gives a terminal density bound valid also for points outside
the escaping set, where the density is zero. -/
theorem mass_cost {Y v f g : ℝ → ℝ} {p γ t : ℝ} {i n : ℕ}
    (ht : 0 ≤ t) (hi : i < n) (hγ : 0 < γ) (hsmall : γ ≤ 1 / 16)
    (hp : p ≤ 1) (hg : ∀ s ∈ Icc 0 t, 0 ≤ g s)
    (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s)
    (hbudget : (∫ s in (0 : ℝ)..t, f s) ≤ γ / 4)
    (ifin : IntervalIntegrable f volume 0 t) (ig : IntervalIntegrable g volume 0 t)
    (hpath : p ≠ 0 →
      ContinuousOn Y (Icc 0 t) ∧ (∀ s ∈ Ioo 0 t, HasDerivAt Y (v s) s) ∧
      IntervalIntegrable v volume 0 t ∧
      (∀ s ∈ Icc 0 t, |Y s| ≤ 1 / 2 → |v s| ≤ f s + g s) ∧
      |Y 0| ≤ γ / 2 ∧
      γ * (1 + ((i : ℝ) + 1) / (2 * n)) + (∫ s in (0 : ℝ)..t, f s) ≤ |Y t|) :
    p ≤ (2 * n / γ) * ∫ s in (0 : ℝ)..t, g s := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  by_cases hp0 : p = 0
  · rw [hp0]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht hg)
  obtain ⟨hy, hv, iv, hbound, h0, hyt⟩ := hpath hp0
  let b := γ * (1 + ((i : ℝ) + 1) / (2 * n))
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ n from hi)
  have hfrac : ((i : ℝ) + 1) / (2 * n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlow : γ ≤ b := le_mul_of_one_le_right hγ.le
    (le_add_of_nonneg_right (by positivity))
  have hupp : b ≤ γ * (1 + 1 / 2) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hfrac _) hγ.le
  have hband : b + (∫ s in (0 : ℝ)..t, f s) ≤ 1 / 2 := by linarith only [hupp, hbudget, hsmall]
  have hcross := crossing_cost ht hy hv iv ifin ig hf hg hbound h0
    (show γ / 2 ≤ b by linarith only [hlow, hγ]) hband hyt
  refine hp.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ, one_mul]
  have hgap : γ / 2 ≤ (∫ s in (0 : ℝ)..t, g s) := by linarith only [hcross, hlow]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  calc
    γ = 2 * 1 * (γ / 2) := by ring
    _ ≤ _ := mul_le_mul (by linarith) hgap (by positivity) (by positivity)

/-- Integrating the crossing estimate gives the second recurrence in
`comparison`, with `cₘ = (2 / γ) * C`. The terminal density `p` includes
the indicator of the escaping set. -/
theorem mass_transport {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Y v g : X → ℝ → ℝ} {p : X → ℝ} {f A : ℝ → ℝ} {t γ C H : ℝ} {i n : ℕ}
    (ht : 0 ≤ t) (hi : i < n) (hγ : 0 < γ) (hsmall : γ ≤ 1 / 16)
    (hp : Integrable p μ) (hg : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Ioc 0 t))))
    (hA : IntervalIntegrable A volume 0 t)
    (hflux : ∀ u ∈ Icc 0 t, (∫ x, g x u ∂μ) ≤ C * H * A u)
    (hf : ∀ s ∈ Icc 0 t, 0 ≤ f s)
    (hbudget : (∫ s in (0 : ℝ)..t, f s) ≤ γ / 4)
    (ifin : IntervalIntegrable f volume 0 t)
    (hpath : ∀ᵐ x ∂μ, p x ≤ 1 ∧ (∀ s ∈ Icc 0 t, 0 ≤ g x s) ∧ (p x ≠ 0 →
      ContinuousOn (Y x) (Icc 0 t) ∧
      (∀ s ∈ Ioo 0 t, HasDerivAt (Y x) (v x s) s) ∧
      IntervalIntegrable (v x) volume 0 t ∧
      (∀ s ∈ Icc 0 t, |Y x s| ≤ 1 / 2 → |v x s| ≤ f s + g x s) ∧
      |Y x 0| ≤ γ / 2 ∧
      γ * (1 + ((i : ℝ) + 1) / (2 * n)) + (∫ s in (0 : ℝ)..t, f s) ≤ |Y x t|)) :
    (∫ x, p x ∂μ) ≤ n * (2 / γ * C) * H * (∫ u in (0 : ℝ)..t, A u) := by
  have hcost : ∀ᵐ x ∂μ, p x ≤ 0 + (2 * n / γ) * (∫ u in (0 : ℝ)..t, g x u) := by
    filter_upwards [hpath, hg.prod_right_ae] with x hx hxg
    rw [zero_add]
    exact mass_cost ht hi hγ hsmall hx.1 hx.2.1 hf hbudget ifin
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hxg) hx.2.2
  refine (transport_integral ht (by positivity) hp hg hA hcost hflux).trans_eq ?_
  ring

open Filter Topology

/-- The moving region for the escaping mass. With lower cutoff zero it
also represents the entire rectangle used for the scalar error. -/
def band (x y a : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1| ≤ x ∧ |z.2| ≤ y} ∩ {z | a ≤ |z.2|}

theorem measurableSet_band (x y a : ℝ) : MeasurableSet (band x y a) :=
  ((measurableSet_le continuous_fst.abs.measurable measurable_const).inter
    (measurableSet_le continuous_snd.abs.measurable measurable_const)).inter
      (measurableSet_le measurable_const continuous_snd.abs.measurable)

private theorem ae_abs_ne (c : ℝ) : ∀ᵐ u : ℝ, |u| ≠ c := by
  filter_upwards [Measure.ae_ne volume c, Measure.ae_ne volume (-c)] with u h h'
  rcases le_total 0 u with hu | hu
  · rwa [abs_of_nonneg hu]
  · rwa [abs_of_nonpos hu, Ne, neg_eq_iff_eq_neg]

private theorem stable_side {s : Set ℝ} {t c : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousWithinAt x s t) (hc : c ≠ x t) :
    ∀ᶠ u in 𝓝[s] t, (c ≤ x u ↔ c ≤ x t) ∧ (x u ≤ c ↔ x t ≤ c) := by
  rcases hc.lt_or_gt with h | h
  · filter_upwards [hx.tendsto.eventually_const_lt h] with u hu
    simp [h.le, hu.le, h.not_ge, hu.not_ge]
  · filter_upwards [hx.tendsto.eventually_lt_const h] with u hu
    simp [h.le, hu.le, h.not_ge, hu.not_ge]

/-- At each fixed time the exceptional set for moving boundaries is a
finite union of null lines. The set is allowed to depend on time. -/
theorem ae_stable_band {s : Set ℝ} {t : ℝ} {x y a : ℝ → ℝ}
    (hx : ContinuousWithinAt x s t) (hy : ContinuousWithinAt y s t)
    (ha : ContinuousWithinAt a s t) :
    ∀ᵐ z : ℝ × ℝ, ∀ᶠ u in 𝓝[s] t, z ∈ band (x u) (y u) (a u) ↔
      z ∈ band (x t) (y t) (a t) := by
  have h₁ : ∀ᵐ z : ℝ × ℝ, |z.1| ≠ x t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_abs_ne _)
  have h₂ : ∀ᵐ z : ℝ × ℝ, |z.2| ≠ y t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_abs_ne _)
  have h₃ : ∀ᵐ z : ℝ × ℝ, |z.2| ≠ a t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_abs_ne _)
  filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃
  filter_upwards [stable_side hx hz₁, stable_side hy hz₂, stable_side ha hz₃] with u hu₁ hu₂ hu₃
  exact and_congr (and_congr hu₁.1 hu₂.1) hu₃.2

/-- Continuity of the two physical mass integrals used by `ou:C3`.
Take `x(t) = ξᵢ B*(t)`, `y(t) = ξᵢ`, and `a(t) = 0` or `yᵢ(t)`.
The fixed bounds `R` and `C` may depend on the strip index. -/
theorem moving_mass {x y a δ : ℝ → ℝ} {s : Set ℝ} {R C : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s)
    (ha : ContinuousOn a s) (hδ : ContinuousOn δ s)
    (hR : ∀ t ∈ s, x t ≤ R ∧ y t ≤ R)
    (hC : 0 ≤ C) (hF : ∀ z, ContinuousOn (fun u => F u z) s)
    (hFm : ∀ t ∈ s, AEStronglyMeasurable (F t) volume)
    (hFb : ∀ t ∈ s, ∀ z ∈ band (x t) (y t) (a t), |F t z| ≤ C) :
    ContinuousOn (fun t => δ t ^ 2 * ∫ z in band (x t) (y t) (a t), F t z) s := by
  refine (hδ.pow 2).mul ?_
  let B := Icc (-R, -R) (R, R)
  let G := fun t => (band (x t) (y t) (a t)).indicator (F t)
  have heq : (fun t => ∫ z in band (x t) (y t) (a t), F t z) =
      (fun t => ∫ z, G t z) := by
    ext t
    exact (integral_indicator (measurableSet_band _ _ _)).symm
  rw [heq]
  have hb : Integrable (B.indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  intro t ht
  refine continuousWithinAt_of_dominated ?_ ?_ hb ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hFm u hu).indicator (measurableSet_band _ _ _)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ band (x u) (y u) (a u)
    · obtain ⟨hxR, hyR⟩ := hR u hu
      have h₁ := abs_le.mp (hz.1.1.trans hxR)
      have h₂ := abs_le.mp (hz.1.2.trans hyR)
      have hzB : z ∈ B := ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
      simpa only [G, indicator_of_mem hz, indicator_of_mem hzB, Real.norm_eq_abs] using hFb u hu z hz
    · simp only [G, indicator_of_notMem hz, norm_zero]
      exact indicator_nonneg (fun _ _ => hC) _
  · filter_upwards [ae_stable_band (hx t ht) (hy t ht) (ha t ht)] with z hz
    by_cases hzt : z ∈ band (x t) (y t) (a t)
    · refine (hF z t ht).congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [hz] with u hu
      exact indicator_of_mem (hu.mpr hzt) _
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [hz] with u hu
      exact indicator_of_notMem (mt hu.mp hzt) _

/-- The physical area factor is included in both masses. -/
noncomputable def bandMass (δ x y a : ℝ) (F : ℝ × ℝ → ℝ) :=
  δ ^ 2 * ∫ z in band x y a, F z

theorem bandMass_nonneg {δ x y a : ℝ} {F : ℝ × ℝ → ℝ} (hF : ∀ z, 0 ≤ F z) :
    0 ≤ bandMass δ x y a F :=
  mul_nonneg (sq_nonneg _) (integral_nonneg hF)

theorem band_subset_rectangle (x y a : ℝ) :
    band x y a ⊆ Icc (-x, -y) (x, y) := by
  intro z hz
  have h₁ := abs_le.mp hz.1.1
  have h₂ := abs_le.mp hz.1.2
  exact ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩

theorem band_finite (x y a : ℝ) : volume (band x y a) < ⊤ :=
  (measure_mono (band_subset_rectangle _ _ _)).trans_lt isCompact_Icc.measure_lt_top

/-- A bounded scalar has mass bounded by the physical area of the full box. -/
theorem bandMass_le_area {δ x y a : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ∀ z, |F z| ≤ 1) :
    bandMass δ x y a F ≤ δ ^ 2 * volume.real (band x y 0) := by
  have hsub : band x y a ⊆ band x y 0 := fun z hz => ⟨hz.1, abs_nonneg z.2⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
  have hi := norm_setIntegral_le_of_norm_le_const (f := F) (band_finite x y a)
    (C := 1) (fun z _ => by simpa only [Real.norm_eq_abs] using hF z)
  rw [Real.norm_eq_abs, one_mul] at hi
  exact (le_abs_self _).trans (hi.trans (measureReal_mono hsub (band_finite _ _ _).ne))

/-- The strict final escape set lies in the last moving band. -/
theorem final_band {x y a δ γ : ℝ} {P : ℝ × ℝ → ℝ}
    (ha : a ≤ 2 * γ) (hP : ∀ z, 0 ≤ P z) (hP₁ : ∀ z, P z ≤ 1)
    (hPm : AEStronglyMeasurable P volume) :
    δ ^ 2 * (∫ z in {z : ℝ × ℝ | |z.1| ≤ x ∧ |z.2| ≤ y} ∩ {z | 2 * γ < |z.2|}, P z)
      ≤ bandMass δ x y a P := by
  have hi : IntegrableOn P (band x y a) := by
    refine (integrableOn_const (C := (1 : ℝ)) (band_finite x y a).ne).mono'
      hPm.restrict ?_
    exact ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hP z)] using hP₁ z)
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (ae_of_all _ hP) ?_) (sq_nonneg δ)
  exact ae_of_all _ fun _ hz => ⟨hz.1, ha.trans hz.2.le⟩

/-- Assembly on the physical rectangles in Lemma 6.21. Here `F` denotes
the absolute tracer difference, `P` the transported density of later
strips, `x i t = ξᵢ B*(t)`, `y i = ξᵢ`, and `a i t = yᵢ(t)`.
The two inputs `hE`, `hm` are the conclusions of `strip_transport` and
`mass_transport`. Time integrability, initial mass control, the iteration
and the restriction to the final escape set are proved here. -/
theorem comparison_on_bands {n : ℕ} {T Q M H C_W ε cₑ cₘ R γ : ℝ}
    {δ : ℝ → ℝ} {x a : ℕ → ℝ → ℝ} {y : ℕ → ℝ}
    {F P : ℝ → ℝ × ℝ → ℝ} {E m : ℕ → ℝ → ℝ}
    (hQ : exp 1 ≤ Q) (hT : T ≤ Q) (hW : 0 ≤ C_W)
    (hM : M = Q ^ (C_W + 6)) (hn : n = ⌈M⌉₊)
    (hH : 0 ≤ H) (hHQ : H ≤ Q ^ (25 / 9 : ℝ))
    (hcₘ : 0 ≤ cₘ) (hc : cₑ + cₘ ≤ Q ^ (2 / 9 : ℝ))
    (hε : 0 ≤ ε) (hεn : ε * n ≤ 1)
    (hδ : ContinuousOn δ (Icc 0 T))
    (hx : ∀ i < n, ContinuousOn (x i) (Icc 0 T))
    (ha : ∀ i < n, ContinuousOn (a i) (Icc 0 T))
    (hR : ∀ i < n, ∀ t ∈ Icc 0 T, x i t ≤ R ∧ y i ≤ R)
    (harea : ∀ t ∈ Icc 0 T, 2 * (δ t ^ 2 * volume.real (band (x 0 t) (y 0) 0)) ≤ 1)
    (hF : ∀ z, ContinuousOn (fun t => F t z) (Icc 0 T))
    (hP : ∀ z, ContinuousOn (fun t => P t z) (Icc 0 T))
    (hFm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (F t) volume)
    (hPm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (P t) volume)
    (hFb : ∀ t ∈ Icc 0 T, ∀ z, F t z ∈ Icc (0 : ℝ) 1)
    (hPb : ∀ t ∈ Icc 0 T, ∀ z, P t z ∈ Icc (0 : ℝ) 1)
    (hEq : ∀ i ≤ n, ∀ t ∈ Icc 0 T, E i t = bandMass (δ t) (x i t) (y i) 0 (F t))
    (hmq : ∀ i ≤ n, ∀ t ∈ Icc 0 T, m i t = bandMass (δ t) (x i t) (y i) (a i t) (P t))
    (hE : ∀ i < n, ∀ t ∈ Icc 0 T, E (i + 1) t ≤ exp (-2 * M) +
      cₑ * H * Q ^ C_W * ∫ u in (0 : ℝ)..t, E i u + ε * m i u)
    (hm : ∀ i < n, ∀ t ∈ Icc 0 T, m (i + 1) t ≤
      n * cₘ * H * ∫ u in (0 : ℝ)..t, E i u + ε * m i u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hfinal : a n t ≤ 2 * γ) :
    δ t ^ 2 * (∫ z in {z : ℝ × ℝ | |z.1| ≤ x n t ∧ |z.2| ≤ y n}, F t z) ≤ exp (-M) ∧
    ε * (δ t ^ 2 * (∫ z in {z : ℝ × ℝ | |z.1| ≤ x n t ∧ |z.2| ≤ y n} ∩
      {z | 2 * γ < |z.2|}, P t z)) ≤ exp (-M) := by
  have hF1 (u) (hu : u ∈ Icc 0 T) (z) : |F u z| ≤ 1 :=
    (abs_of_nonneg (hFb u hu z).1).trans_le (hFb u hu z).2
  have hP1 (u) (hu : u ∈ Icc 0 T) (z) : |P u z| ≤ 1 :=
    (abs_of_nonneg (hPb u hu z).1).trans_le (hPb u hu z).2
  have hE0 (i) (hi : i ≤ n) (u) (hu : u ∈ Icc 0 T) : 0 ≤ E i u := by
    rw [hEq i hi u hu]
    exact bandMass_nonneg (fun z => (hFb u hu z).1)
  have hm0 (i) (hi : i ≤ n) (u) (hu : u ∈ Icc 0 T) : 0 ≤ m i u := by
    rw [hmq i hi u hu]
    exact bandMass_nonneg (fun z => (hPb u hu z).1)
  have hn₁ : 1 ≤ (n : ℝ) := by
    have hMn : M ≤ n := hn ▸ Nat.le_ceil M
    rw [hM] at hMn
    exact (one_le_rpow ((one_le_exp zero_le_one).trans hQ) (by linarith)).trans hMn
  have hε₁ := (le_mul_of_one_le_right hε hn₁).trans hεn
  have hzero (u) (hu : u ∈ Icc 0 T) : E 0 u + ε * m 0 u ≤ 1 := by
    refine (add_le_add_right (mul_le_of_le_one_left (hm0 0 (Nat.zero_le _) u hu) hε₁) _).trans ?_
    rw [hEq 0 (Nat.zero_le _) u hu, hmq 0 (Nat.zero_le _) u hu]
    refine (add_le_add (bandMass_le_area (hF1 u hu)) (bandMass_le_area (hP1 u hu))).trans ?_
    rw [← two_mul]
    exact harea u hu
  have hint (i) (hi : i < n) :
      IntervalIntegrable (fun u => E i u + ε * m i u) volume 0 T := by
    have hEc : ContinuousOn (E i) (Icc 0 T) :=
      (moving_mass (hx i hi) continuousOn_const continuousOn_const hδ (hR i hi)
        zero_le_one hF hFm (fun u hu z _ => hF1 u hu z)).congr (hEq i hi.le)
    have hmc : ContinuousOn (m i) (Icc 0 T) :=
      (moving_mass (hx i hi) continuousOn_const (ha i hi) hδ (hR i hi)
        zero_le_one hP hPm (fun u hu z _ => hP1 u hu z)).congr (hmq i hi.le)
    exact ContinuousOn.intervalIntegrable_of_Icc (ht.1.trans ht.2)
      (hEc.add (continuousOn_const.mul hmc))
  obtain ⟨hEfin, hmfin⟩ := comparison hQ hT hW hM hn hH hHQ hcₘ hc hε hεn
    hE0 hm0 hint hzero hE hm ht
  rw [hEq n le_rfl t ht] at hEfin
  rw [hmq n le_rfl t ht] at hmfin
  constructor
  · simpa [bandMass, band, abs_nonneg] using hEfin
  · exact (mul_le_mul_of_nonneg_left (final_band hfinal
      (fun z => (hPb t ht z).1) (fun z => (hPb t ht z).2) (hPm t ht)) hε).trans hmfin

end Gsqg.Recurrence
