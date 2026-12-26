module

public import Gsqg.Plane.IncrementDerivative
public import Gsqg.Plane.Local.Velocity

/-!
# Uniform high-order velocity bounds independent of the scalar's mass

A quantitative interpolation inequality controls the penultimate
derivative by the scalar and its highest derivative. Applying the
one-derivative estimate to directional derivatives then gives every
positive order, without any weighted seminorm of the scalar.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric LineDeriv
open scoped ContDiff

namespace Gsqg.Plane

variable {α M N : ℝ}

private theorem derivative_variation (n : ℕ) (f : Data)
    (hN : ∀ z, ‖iteratedFDeriv ℝ (n + 2) f z‖ ≤ N) (x y : E) :
    ‖fderiv ℝ (iteratedFDeriv ℝ n f) y - fderiv ℝ (iteratedFDeriv ℝ n f) x‖ ≤
      N * ‖y - x‖ := by
  have h : ‖iteratedFDeriv ℝ (n + 1) f y - iteratedFDeriv ℝ (n + 1) f x‖ ≤
      N * ‖y - x‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (s := univ) _ _ convex_univ (mem_univ x) (mem_univ y)
    · exact fun z _ => (f.smooth ⊤).differentiable_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top (n + 1)) z
    · intro z _
      rw [norm_fderiv_iteratedFDeriv]
      exact hN z
  let T := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
  have ht := T.isometry.dist_eq (fderiv ℝ (iteratedFDeriv ℝ n f) y)
    (fderiv ℝ (iteratedFDeriv ℝ n f) x)
  rw [dist_eq_norm, dist_eq_norm] at ht
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply] at h
  exact ht.ge.trans h

private theorem derivative_interpolation (n : ℕ) (f : Data)
    (hM : ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ M)
    (hN : ∀ z, ‖iteratedFDeriv ℝ (n + 2) f z‖ ≤ N)
    {r : ℝ} (hr : 0 < r) (x : E) :
    ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ (2 * M + N * r * r) / r := by
  have hm := (norm_nonneg _).trans (hM 0)
  have hn := (norm_nonneg _).trans (hN 0)
  rw [← norm_fderiv_iteratedFDeriv]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  let y := x + r • v
  have hy : y - x = r • v := add_sub_cancel_left x (r • v)
  have hy' : ‖y - x‖ = r := by rw [hy, norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le]
  have hvar (z : E) (hz : z ∈ closedBall x r) :
      ‖fderiv ℝ (iteratedFDeriv ℝ n f) z - fderiv ℝ (iteratedFDeriv ℝ n f) x‖ ≤ N * r := by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (derivative_variation n f hN x z).trans (mul_le_mul_of_nonneg_left hz hn)
  have hrem := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (f.smooth ⊤).differentiable_iteratedFDeriv
      (mod_cast ENat.natCast_lt_top n) z) hvar (convex_closedBall x r)
    (mem_closedBall_self hr.le) (show y ∈ closedBall x r by rw [mem_closedBall, dist_eq_norm, hy'])
  have hdiff : ‖iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n f x‖ ≤ 2 * M := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM y) (hM x))
  have ht := (norm_le_insert _ (fderiv ℝ (iteratedFDeriv ℝ n f) x (y - x))).trans
    (add_le_add hdiff hrem)
  rw [hy', hy, map_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_comm r] at ht
  exact (le_div_iff₀ hr).mpr ht

/-- An unweighted interpolation estimate. Only the top derivative and
the zeroth-order norm enter the bound, with an explicit order dependence. -/
theorem norm_iteratedFDeriv_penultimate_le (f : Data) (n : ℕ)
    (hM : ∀ z, ‖f z‖ ≤ M) (hN : ∀ z, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (8 : ℝ) ^ n * (M + N) := by
  have hm := (norm_nonneg _).trans (hM 0)
  induction n generalizing N x with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact (hM x).trans (le_add_of_nonneg_right ((norm_nonneg _).trans (hN 0)))
  | succ n ih =>
    let C := (8 : ℝ) ^ n
    let S := SchwartzMap.seminorm ℝ 0 (n + 1) f
    have hn := (norm_nonneg _).trans (hN 0)
    have hc : 1 ≤ C := one_le_pow₀ (by norm_num)
    have hs (z : E) : ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ S :=
      f.norm_iteratedFDeriv_le_seminorm ℝ (n + 1) z
    have hs₀ := (norm_nonneg _).trans (hs 0)
    have hp : 0 < 4 * C := by linarith
    have h : S ≤ (M + S) / 2 + N * (4 * C) := by
      apply SchwartzMap.seminorm_le_bound ℝ 0 (n + 1) f (by positivity)
      intro z
      rw [pow_zero, one_mul]
      refine (derivative_interpolation n f (ih hs) hN hp z).trans_eq ?_
      rw [div_eq_iff hp.ne']
      unfold C
      ring
    refine (hs x).trans ?_
    rw [pow_succ]
    change S ≤ C * 8 * (M + N)
    linarith [mul_le_mul_of_nonneg_right hc hm]

private theorem tensor_directional_bound (f : Data) {n : ℕ} (v : Fin n → E)
    (hN : ∀ z, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ N) (x : E) :
    ‖fderiv ℝ (⇑(∂^{v} f) : E → ℝ) x‖ ≤ N * ∏ i, ‖v i‖ := by
  have hn := (norm_nonneg _).trans (hN 0)
  have he : (⇑(∂^{v} f) : E → ℝ) = fun y => iteratedFDeriv ℝ n f y v :=
    funext fun _ => SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro w
  have hd := (f.smooth ⊤).differentiable_iteratedFDeriv
    (m := n) (mod_cast ENat.natCast_lt_top n) x
  rw [fderiv_continuousMultilinear_apply_const_apply hd]
  refine ((fderiv ℝ (iteratedFDeriv ℝ n f) x w).le_opNorm v).trans ?_
  refine (mul_le_mul_of_nonneg_right
    ((fderiv ℝ (iteratedFDeriv ℝ n f) x).le_opNorm w) (by positivity)).trans ?_
  rw [norm_fderiv_iteratedFDeriv, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hN x) (by positivity)) (norm_nonneg _)

/-- At every positive order the velocity interpolates between the two
adjacent scalar derivatives, with the same constant at all orders. -/
theorem norm_iteratedFDeriv_velocity_le_interpolation (ha : 0 < α) (hu : α < 1) (n : ℕ)
    (f : Data) (hM : ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ M)
    (hN : ∀ z, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ (n + 1) (velocity α f) x‖ ≤
      gradientConstant α * M ^ (1 - α) * N ^ α := by
  have hm := (norm_nonneg _).trans (hM 0)
  have hn := (norm_nonneg _).trans (hN 0)
  have hc := gradientConstant_nonneg ha hu
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  let w := Fin.tail v
  let p := ∏ i, ‖w i‖
  have h₀ : 0 ≤ p := by unfold p; positivity
  have hb (z : E) : ‖(∂^{w} f) z‖ ≤ M * p := by
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    exact ((iteratedFDeriv ℝ n f z).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hM z) h₀)
  have he : p ^ (1 - α) * p ^ α = p := by
    rcases h₀.eq_or_lt with hz | hp
    · rw [← hz, Real.zero_rpow ha.ne', mul_zero]
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  rw [Local.velocity_iterated ha hu f, iteratedLineDerivOp_succ_left,
    ← Local.velocity_lineDeriv ha hu, Fin.prod_univ_succ]
  refine ((fderiv ℝ (velocity α (∂^{w} f)) x).le_opNorm (v 0)).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_fderiv_velocity_le_interpolation ha hu _
    hb (tensor_directional_bound f w hN) x) (norm_nonneg _)).trans_eq ?_
  change gradientConstant α * (M * p) ^ (1 - α) * (N * p) ^ α * ‖v 0‖ =
    gradientConstant α * M ^ (1 - α) * N ^ α * (‖v 0‖ * p)
  rw [Real.mul_rpow hm h₀, Real.mul_rpow hn h₀]
  conv_rhs =>
    rw [← he]
  ring

/-- The high derivative estimate in terms of the highest derivative
and amplitude, valid globally and without a mass term. -/
theorem norm_iteratedFDeriv_velocity_le (ha : 0 < α) (hu : α < 1) (n : ℕ)
    (f : Data) (hM : ∀ z, ‖f z‖ ≤ M)
    (hN : ∀ z, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ (n + 1) (velocity α f) x‖ ≤
      gradientConstant α * (8 : ℝ) ^ n * (M + N) := by
  have hm := (norm_nonneg _).trans (hM 0)
  have hn := (norm_nonneg _).trans (hN 0)
  let B := (8 : ℝ) ^ n * (M + N)
  have hb : N ≤ B := (le_add_of_nonneg_left hm).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  have he : B ^ (1 - α) * B ^ α = B := by
    rcases (hn.trans hb).eq_or_lt with hz | hp
    · rw [← hz, Real.zero_rpow ha.ne', mul_zero]
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  refine (norm_iteratedFDeriv_velocity_le_interpolation ha hu n f
    (norm_iteratedFDeriv_penultimate_le f n hM hN) (fun z => (hN z).trans hb) x).trans_eq ?_
  rw [mul_assoc, he, mul_assoc]

end Gsqg.Plane
