module

public import Gsqg.GradientControl
public import Gsqg.PicardEnergy

@[expose] public section

/-!
# A common gradient interval for the frozen-velocity construction of ou:local

The trajectory argument uses only the velocity of the previous iterate.
In particular, the length of the interval does not depend on higher
derivatives of the datum, the mean or the number of steps.
-/

noncomputable section
namespace Gsqg.Picard

open Gsqg.Transport Gsqg.GradientControl Gsqg.PicardEnergy MeasureTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

variable {α S t C M B : ℝ} {f : Field} {a θ : Path} {u : Velocity}

def radius (M : ℝ) : ℝ := 2 * M * Real.sqrt (2 * Real.exp 1)

def speed (C M : ℝ) : ℝ := 2 * C * (2 * radius M)

def duration (C M : ℝ) : ℝ := 1 / (1 + 4 * speed C M)

theorem radius_lower (hM : 0 ≤ M) : 2 * M ≤ radius M := by
  have h1 := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)
  exact le_mul_of_one_le_right (by positivity) (Real.le_sqrt_of_sq_le (by linarith))

theorem radius_nonneg (hM : 0 ≤ M) : 0 ≤ radius M :=
  (by positivity : 0 ≤ 2 * M).trans (radius_lower hM)

theorem speed_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 ≤ speed C M := by
  unfold speed
  have := radius_nonneg hM
  positivity

theorem duration_positive (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 < duration C M := by
  unfold duration
  have := speed_nonneg hC hM
  positivity

theorem duration_bound (hC : 0 ≤ C) (hM : 0 ≤ M) (hS : S ≤ duration C M)
    (ht : t ∈ Icc 0 S) : 4 * (t * speed C M) ≤ 1 := by
  have := speed_nonneg hC hM
  have h := (le_div_iff₀ (by positivity : 0 < 1 + 4 * speed C M)).mp (ht.2.trans hS)
  linarith [ht.1]

theorem smooth_velocity (h : Step α S f a θ u) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ (u t) :=
  h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)

theorem step_velocity_gradient (hb : Uniqueness.OperatorBound α C)
    (h : Step α S f a θ u) (ht : t ∈ Icc 0 S) (ha : SmoothPeriodic (a t)) (x : Point) :
    ‖fderiv ℝ (u t) x‖ ≤ 2 * C * (gradSup (a t)).toReal := by
  have hv := smooth_velocity h ht
  have hp := h.velocityPeriodic _ ht
  rw [mul_assoc]
  refine linear_bound _ (derivative_bound hb ha hv hp ?_ (gradSize_fst _) x)
    (derivative_bound hb ha hv hp ?_ (gradSize_snd _) x)
  all_goals
    exact Parseval.velocity_derivative (ha.1.of_le (by simp)) ha.2 (h.velocity ht) hp
      (h.law _ ht) _

theorem step_trajectory (h : Step α S f a θ u) (ht : t ∈ Icc 0 S)
    (hd : ∀ r ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (u r) x‖ ≤ B) (x : Point) :
    ∃ X, X t = x ∧ Trajectory S u X := by
  have hK (r : ℝ) (hr : r ∈ Icc 0 S) : LipschitzWith B.toNNReal (u r) :=
    lipschitzWith_of_nnNorm_fderiv_le ((h.velocity hr).differentiable (by simp))
      (fun y => (hd r hr y).trans (Real.le_coe_toNNReal B))
  obtain ⟨L, hL⟩ := compact_bound h.velocitySmooth.continuousOn h.velocityPeriodic
  have hp : IsPicardLindelof u ⟨t,ht⟩ x (L * S.toNNReal) 0 L B.toNNReal := by
    refine ⟨fun r hr => (hK r hr).lipschitzOnWith,
      fun z _ => h.velocitySmooth.continuousOn.uncurry_right z trivial,
      fun r hr z _ => hL r hr z, ?_⟩
    change (L : ℝ) * max (S - t) (t - 0) ≤ (↑(L * S.toNNReal) : ℝ) - ↑(0 : ℝ≥0)
    rw [NNReal.coe_mul, Real.coe_toNNReal S h.positive.le, NNReal.coe_zero, sub_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ ht.1) ht.2) L.coe_nonneg
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem step_transported (h : Step α S f a θ u) {X : ℝ → Point} (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : θ t (X t) = f (X 0) := by
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => θ r (X r)) (f' := fun _ => (0 : ℝ))
    (C := 0) (fun _ hr => passive_along h.positive h.smooth h.transport hX hr)
    (by simp) (left_mem_Icc.mpr h.positive.le) ht
  simpa [h.initial, sub_eq_zero] using he

theorem step_lipschitz (h : Step α S f a θ u) (hf : SmoothPeriodic f)
    (hB : 0 ≤ B) (hd : ∀ r ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (u r) x‖ ≤ B)
    (ht : t ∈ Icc 0 S) (x y : Point) :
    ‖θ t x - θ t y‖ ≤ 2 * (gradSup f).toReal * Real.sqrt (2 * Real.exp (4 * (t * B))) *
      ‖x-y‖ := by
  obtain ⟨X, rfl, hX⟩ := step_trajectory h ht hd x
  obtain ⟨Y, rfl, hY⟩ := step_trajectory h ht hd y
  rw [step_transported h hX ht, step_transported h hY ht, mul_assoc (2 * (gradSup f).toReal)]
  refine (field_lipschitz hf _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hXt : Trajectory t u X := fun r hr => (hX r (hsub hr)).mono hsub
  have hYt : Trajectory t u Y := fun r hr => (hY r (hsub hr)).mono hsub
  have hlip (r : ℝ) (hr : r ∈ Icc 0 t) (z w : Point) :
      ‖u r z - u r w‖ ≤ B * ‖z - w‖ :=
    (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (h.velocity (hsub hr)).differentiable (by simp) x)
      (fun x _ => hd r (hsub hr) x) (mem_univ w) (mem_univ z)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    inverse_distance ht.1 hXt hYt (continuousOn_const (c := B)) (fun _ _ => hB) hlip

theorem step_gradient (hC : 0 ≤ C) (hM : 0 ≤ M) (hb : Uniqueness.OperatorBound α C)
    (hf : SmoothPeriodic f) (hg : (gradSup f).toReal ≤ M) (hS : S ≤ duration C M)
    (h : Step α S f a θ u) (ha : ∀ r ∈ Icc 0 S, SmoothPeriodic (a r))
    (hd : ∀ r ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (a r) x‖ ≤ radius M)
    (ht : t ∈ Icc 0 S) (x : Point) : ‖fderiv ℝ (θ t) x‖ ≤ radius M := by
  have hv (r : ℝ) (hr : r ∈ Icc 0 S) (z : Point) : ‖fderiv ℝ (u r) z‖ ≤ speed C M :=
    (step_velocity_gradient hb h hr (ha r hr) z).trans
      (mul_le_mul_of_nonneg_left (gradSup_le_of_fderiv_le (radius_nonneg hM) (hd r hr))
        (by positivity))
  refine norm_fderiv_le_of_lip' ℝ (radius_nonneg hM) (Eventually.of_forall fun y => ?_)
  refine (step_lipschitz h hf (speed_nonneg hC hM) hv ht y x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num)) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (duration_bound hC hM hS ht))
      (by norm_num))) (Real.sqrt_nonneg _) (by positivity)

theorem iterate_smooth {w : ℕ → Path} {v : ℕ → Velocity} (hf : SmoothPeriodic f)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (v n)) (h0 : ∀ r ∈ Icc 0 S, w 0 r = f)
    (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 S) : SmoothPeriodic (w n r) := by
  cases n with
  | zero => rw [h0 r hr]; exact hf
  | succ n => exact (h n).slice hr

/-- Every Picard iterate satisfies the same derivative bound on this interval.
This is the first-order input to the L² contraction and the higher jet induction. -/
theorem uniform_gradient {w : ℕ → Path} {v : ℕ → Velocity}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hb : Uniqueness.OperatorBound α C)
    (hf : SmoothPeriodic f) (hg : (gradSup f).toReal ≤ M) (hS : S ≤ duration C M)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (v n)) (h0 : ∀ r ∈ Icc 0 S, w 0 r = f)
    (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 S) (x : Point) :
    ‖fderiv ℝ (w n r) x‖ ≤ radius M := by
  induction n generalizing r x with
  | zero =>
    rw [h0 r hr]
    exact (field_gradient hf x).trans
      ((mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)).trans (radius_lower hM))
  | succ n ih =>
    exact step_gradient hC hM hb hf hg hS (h n) (iterate_smooth hf h h0 n) ih hr x

end Gsqg.Picard
