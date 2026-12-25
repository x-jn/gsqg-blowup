module

public import Gsqg.Transport
public import Gsqg.Uniqueness
public import Gsqg.Parseval

@[expose] public section

/-!
# Continuation estimates via the lifted flow

Assuming the spatial multiplier bound of ou:ker, the velocity is Lipschitz
with constant controlled by the Euclidean gradient supremum of the scalar.
The inverse flow then gives an a priori gradient estimate involving only
the first derivative of the initial datum and the integrated gradient budget.
-/

noncomputable section
namespace Gsqg.GradientControl

open MeasureTheory Set Filter Gsqg.Transport
open scoped ContDiff ENNReal Topology

variable {α t S C : ℝ} {θ : Path} {u : Velocity} {f : Field}

theorem derivative_bound {v : Point → Point} (hb : Uniqueness.OperatorBound α C)
    (hf : SmoothPeriodic f) (hv : ContDiff ℝ ∞ v) (hp : Periodic v)
    {e : Point} (hd : VelocityLaw α (fun x => fderiv ℝ f x e) (fun x => fderiv ℝ v x e))
    (he : ∀ x, |fderiv ℝ f x e| ≤ gradSize f x) (x : Point) :
    ‖fderiv ℝ v x e‖ ≤ C * (gradSup f).toReal := by
  have h1 : SmoothPeriodic (fun x => fderiv ℝ f x e) :=
    ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, fun x k => by
      exact congrArg (fun L : Point →L[ℝ] ℝ => L e) (Quotient.periodic_fderiv hf.2 x k)⟩
  have h2 : SmoothPeriodic (fun _ => 0) := ⟨contDiff_const, fun _ _ => rfl⟩
  have h3 : Continuous (fun x => fderiv ℝ v x e) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have h4 : Periodic (fun x => fderiv ℝ v x e) := fun x k => by
    exact congrArg (fun L : Point →L[ℝ] Point => L e) (Quotient.periodic_fderiv hp x k)
  have h5 : VelocityLaw α (fun _ => 0) (fun _ => 0) := by
    intro k
    simp [fourier]
  have h6 (y : Point) (hy : y ∈ cell) : |fderiv ℝ f y e - 0| ≤ (gradSup f).toReal := by
    rw [sub_zero]
    exact (he y).trans ((ENNReal.ofReal_le_iff_le_toReal
      (Gradient.finite (Gradient.gradSize_continuous hf.1).continuousOn)).mp
      (Gradient.gradSize_le f hy))
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [Quotient.periodic_fderiv hp]
  simpa only [sub_zero] using
    hb h1 h2 h3 continuous_const h4 (fun _ _ => rfl) hd h5 _ h6 y hy

theorem linear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Point →L[ℝ] E) (h1 : ‖L (1,0)‖ ≤ C) (h2 : ‖L (0,1)‖ ≤ C) :
    ‖L‖ ≤ 2 * C := by
  have hc := (norm_nonneg _).trans h1
  refine L.opNorm_le_bound (by positivity) fun x => ?_
  have he : x = x.1 • ((1,0) : Point) + x.2 • ((0,1) : Point) := by ext <;> simp
  calc
    ‖L x‖ = ‖x.1 • L (1,0) + x.2 • L (0,1)‖ := by
      rw [← map_smul, ← map_smul, ← map_add, ← he]
    _ ≤ ‖x.1 • L (1,0)‖ + ‖x.2 • L (0,1)‖ := norm_add_le _ _
    _ ≤ ‖x‖ * C + ‖x‖ * C := by
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul (norm_fst_le x) h1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le x) h2 (norm_nonneg _) (norm_nonneg _))
    _ = 2 * C * ‖x‖ := by ring

theorem gradSize_fst (g : Field) (x : Point) :
    |fderiv ℝ g x (1,0)| ≤ gradSize g x :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem gradSize_snd (g : Field) (x : Point) :
    |fderiv ℝ g x (0,1)| ≤ gradSize g x :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem velocity_gradient (hb : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) (x : Point) :
    ‖fderiv ℝ (u t) x‖ ≤ 2 * C * (gradSup (θ t)).toReal := by
  have hh := Lifetime.slice h ht
  have hv := velocity_slice h ht
  have hp := h.velocityPeriodic _ ht
  have hl := h.law _ ht
  rw [mul_assoc]
  refine linear_bound _ (derivative_bound hb hh hv hp ?_ (gradSize_fst _) x)
    (derivative_bound hb hh hv hp ?_ (gradSize_snd _) x)
  all_goals
    exact Parseval.velocity_derivative (hh.1.of_le (by simp)) hh.2 (hv.of_le (by simp)) hp hl _

theorem field_gradient (hf : SmoothPeriodic f) (x : Point) :
    ‖fderiv ℝ f x‖ ≤ 2 * (gradSup f).toReal := by
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [Quotient.periodic_fderiv hf.2]
  have h := (ENNReal.ofReal_le_iff_le_toReal
    (Gradient.finite (Gradient.gradSize_continuous hf.1).continuousOn)).mp
    (Gradient.gradSize_le f hy)
  exact linear_bound _ ((gradSize_fst f y).trans h) ((gradSize_snd f y).trans h)

theorem gradSup_le_of_fderiv_le (hC : 0 ≤ C) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ C) :
    (gradSup f).toReal ≤ 2 * C := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal ?_
  have hd (v : Point) (hv : ‖v‖ ≤ 1) : (fderiv ℝ f x v) ^ 2 ≤ C ^ 2 := by
    have h := ((fderiv ℝ f x).unit_le_opNorm v hv).trans (hb x)
    simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
  apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * C)).mpr
  nlinarith [hd (1,0) (by simp), hd (0,1) (by simp)]

theorem velocity_lipschitz (hb : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) (x y : Point) :
    ‖u t x - u t y‖ ≤ 2 * C * (gradSup (θ t)).toReal * ‖x - y‖ := by
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (velocity_slice h ht).differentiable (by simp) x)
    (fun z _ => velocity_gradient hb h ht z) (mem_univ y) (mem_univ x)

/-- A pointwise Lipschitz bound for the initial lift of any closed solution. -/
theorem field_lipschitz (hf : SmoothPeriodic f) (x y : Point) :
    ‖f x - f y‖ ≤ 2 * (gradSup f).toReal * ‖x - y‖ :=
  (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.1.differentiable (by simp) x)
    (fun z _ => field_gradient hf z) (mem_univ y) (mem_univ x)

/-- Cumulative dependence of the inverse Lipschitz bound on the integrated
gradient. No assumption on the flow map or on solutions beyond S is needed. -/
theorem backward_bound (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ u) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hg : (∫⁻ t in Ico 0 S, gradSup (θ t)) ≤ B) {X Y : ℝ → Point}
    (hx : Trajectory S u X) (hy : Trajectory S u Y) :
    ‖X 0 - Y 0‖ ≤ Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal))) * ‖X S - Y S‖ := by
  have hc : ContinuousOn (fun t => (gradSup (θ t)).toReal) (Icc 0 S) :=
    ENNReal.continuousOn_toReal.comp (Gradient.closed_continuousOn h)
      (fun _ ht => Gradient.closed_finite h ht)
  have hdist := inverse_distance h.positive.le hx hy
    ((continuousOn_const (c := 2 * C)).mul hc)
    (fun _ _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (fun _ ht => velocity_lipschitz hb h ht)
  simp only [Pi.mul_apply] at hdist
  rw [intervalIntegral.integral_const_mul, Lifetime.gradient_integral h] at hdist
  have hi := (ENNReal.toReal_le_toReal (Gradient.closed_lintegral_ne_top h) hB).mpr hg
  exact hdist.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (by positivity)) (by norm_num))) (by norm_num)))
    (norm_nonneg _))

theorem transported_lipschitz (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ u) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hg : (∫⁻ t in Ico 0 S, gradSup (θ t)) ≤ B) (x y : Point) :
    ‖θ S x - θ S y‖ ≤
      2 * (gradSup f).toReal * Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal))) * ‖x - y‖ := by
  have hf : SmoothPeriodic f := h.initial ▸ Lifetime.slice h (left_mem_Icc.mpr h.positive.le)
  have hs := right_mem_Icc.mpr h.positive.le
  obtain ⟨X, rfl, hX⟩ := exists_trajectory h hs x
  obtain ⟨Y, rfl, hY⟩ := exists_trajectory h hs y
  rw [transported h hX hs, transported h hY hs, mul_assoc (2 * (gradSup f).toReal)]
  exact (field_lipschitz hf _ _).trans
    (mul_le_mul_of_nonneg_left (backward_bound hC hb h hB hg hX hY) (by positivity))

/-- Continuation estimate in the gradient seminorm. -/
theorem integral_control (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C) :
    Lifetime.IntegralControl α (fun g => (gradSup g).toReal) := by
  intro f B hB
  let M := 2 * (gradSup f).toReal * Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal)))
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨2 * M, ?_⟩
  intro S θ u h hg
  exact gradSup_le_of_fderiv_le hm fun x =>
    norm_fderiv_le_of_lip' ℝ hm (Eventually.of_forall fun y =>
      transported_lipschitz hC hb h hB hg y x)

/-- Reduction of ou:local(i) to the velocity kernel and short-time existence
on bounded gradient sets. The latter is an additional analytic theorem still
needed for this route. -/
theorem local_theory_of_kernel {K : Point → Point} (hi : IntegrableOn K cell)
    (hr : Uniqueness.Represents α K)
    (ht : Lifetime.UniformDuration α (fun g => (gradSup g).toReal)) :
    LocalTheory α :=
  Lifetime.local_theory (Uniqueness.unique_of_kernel hi hr) ht
    (integral_control (integral_nonneg fun _ => norm_nonneg _)
      (Uniqueness.operator_of_kernel hi hr))

end Gsqg.GradientControl
