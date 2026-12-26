module

public import Gsqg.Plane.Local.Weights
public import Gsqg.Plane.Kernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The velocity acting on a single weighted space of continuous functions

Two powers of the Japanese bracket squared suffice to control the far
field. Keeping the integration variable Euclidean lets the change of
variables in the velocity law use translation and reflection alone.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric

namespace Gsqg.Plane.Local

def BddInput (a : Field) : Prop := Continuous a ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ y, W 2 y * |a y| ≤ M

variable {α S t : ℝ} {a b : Field}

theorem R0.input {g : Z → ℝ} (h : R0 S true g) (ht : t ∈ Icc 0 S) :
    BddInput (fun y => g (t,y)) := by
  obtain ⟨M,hM,hb⟩ := h.2 2 (.inl rfl)
  refine ⟨h.1.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,trivial⟩), M,hM,fun y => ?_⟩
  exact hb (t,y) ⟨ht,trivial⟩

theorem BddInput.add (ha : BddInput a) (hb : BddInput b) : BddInput (a+b) := by
  obtain ⟨ca,A,hA,ha⟩ := ha
  obtain ⟨cb,B,hB,hb⟩ := hb
  refine ⟨ca.add cb, A+B, add_nonneg hA hB, fun y => ?_⟩
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (W_nonneg _ _)).trans ?_
  rw [mul_add]
  exact add_le_add (ha y) (hb y)

theorem BddInput.smul (ha : BddInput a) (c : ℝ) : BddInput (c • a) := by
  obtain ⟨ca,A,hA,ha⟩ := ha
  refine ⟨ca.const_smul c, |c| * A, by positivity, fun y => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ha y) (abs_nonneg _)

theorem BddInput.sub (ha : BddInput a) (hb : BddInput b) : BddInput (a-b) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using ha.add (hb.smul (-1))

theorem BddInput.translate (ha : BddInput a) (h : Point) :
    BddInput (fun y => a (y+h)) := by
  obtain ⟨ca,A,hA,ha⟩ := ha
  refine ⟨ca.comp (continuous_id.add continuous_const), (2 * Q h)^2 * A,
    by positivity, fun y => ?_⟩
  refine (mul_le_mul_of_nonneg_right (W_triangle 2 y h) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha (y+h)) (sq_nonneg _)

theorem K_translate (α : ℝ) (a : Field) (h : Point) (x : Point) :
    K α (fun y => a (y+h)) x = K α a (x+h) := by
  simp only [K, sub_add_eq_add_sub]

theorem K_pull (α : ℝ) (f : Data) (x : Point) :
    K α (pull f) x = L.symm (velocity α f (L x)) := by
  unfold K velocity
  rw [← integral_sub_left_eq_self (fun y => f y • kernel α (L x - y)) volume (L x)]
  simp only [pull, map_sub, L.apply_symm_apply, sub_sub_cancel]

private def tail (z : E) : ℝ := ((1 + ‖z‖^2)^2)⁻¹

private theorem tail_integrable : Integrable tail := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E))
    (r := 4) (by simp [E]; norm_num)
  rw [show (-(4 : ℝ) / 2) = -2 by norm_num] at h
  convert h using 1
  funext z
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  rfl

private def major (α : ℝ) (x : Point) (z : E) : ℝ :=
  kernelNear α 1 z + α * rieszConstant α * tail (L x - z)

private theorem major_integrable (ha : 0 < α) (hb : α < 1) (x : Point) :
    Integrable (major α x) :=
  (kernelNear_integrable ha hb 1).add
    ((tail_integrable.comp_sub_left (L x)).const_mul _)

private theorem major_bound (ha : 0 < α) (hb : α < 1) {A : ℝ}
    (h : ∀ y, W 2 y * |a y| ≤ A) (x : Point) (z : E) :
    ‖a (x-L.symm z) • kernel α z‖ ≤ A * major α x z := by
  have hr := mul_pos ha (rieszConstant_pos ha hb)
  have hnear : |a (x-L.symm z)| ≤ A :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_W 2 _)).trans (h _)
  have hA := (abs_nonneg _).trans hnear
  rw [norm_smul, Real.norm_eq_abs, major, kernelNear]
  by_cases hz : z ∈ ball (0 : E) 1
  · rw [indicator_of_mem hz]
    refine (mul_le_mul_of_nonneg_right hnear (norm_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA
    exact le_add_of_nonneg_right (mul_nonneg hr.le (by unfold tail; positivity))
  rw [indicator_of_notMem hz, zero_add]
  rw [mem_ball_zero_iff, not_lt] at hz
  have ht : |a (x-L.symm z)| ≤ A * tail (L x-z) := by
    have hw := h (x - L.symm z)
    rw [W, Q_eq, map_sub, L.apply_symm_apply] at hw
    rw [tail, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hw
  exact (mul_le_mul ht (norm_kernel_le_outside_unit ha hb hz)
    (norm_nonneg _) ((abs_nonneg _).trans ht)).trans_eq (by ring)

theorem BddInput.integrable (h : BddInput a) (ha : 0 < α) (hb : α < 1) (x : Point) :
    Integrable (fun z : E => a (x-L.symm z) • kernel α z) := by
  obtain ⟨hc,A,_,h⟩ := h
  exact ((major_integrable ha hb x).const_mul A).mono'
    (((hc.comp (continuous_const.sub L.symm.continuous)).measurable.smul
      (measurable_kernel α)).aestronglyMeasurable)
    (.of_forall (major_bound ha hb h x))

theorem K_add (ha : 0 < α) (hb : α < 1) (hf : BddInput a) (hg : BddInput b) :
    K α (a+b) = K α a + K α b := by
  funext x
  simp only [K, Pi.add_apply, add_smul]
  rw [integral_add (hf.integrable ha hb x) (hg.integrable ha hb x), map_add]

theorem K_sub (ha : 0 < α) (hb : α < 1) (hf : BddInput a) (hg : BddInput b) :
    K α (a-b) = K α a - K α b := by
  funext x
  simp only [K, Pi.sub_apply, sub_smul]
  rw [integral_sub (hf.integrable ha hb x) (hg.integrable ha hb x), map_sub]

theorem K_smul (_ha : 0 < α) (_hb : α < 1) (_hf : BddInput a) (c : ℝ) :
    K α (c • a) = c • K α a := by
  funext x
  simp only [K, Pi.smul_apply, smul_assoc, integral_smul, map_smul]

def OperatorBound (α C : ℝ) : Prop := ∀ (a : Field) (A : ℝ), Continuous a →
  0 ≤ A → (∀ y, W 2 y * |a y| ≤ A) → ∀ x, ‖K α a x‖ ≤ C * A

theorem K_bound (ha : 0 < α) (hb : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Field) (A : ℝ), Continuous a → 0 ≤ A →
      (∀ y, W 2 y * |a y| ≤ A) → ∀ x, ‖K α a x‖ ≤ C * A := by
  let c := (∫ z, kernelNear α 1 z) + α * rieszConstant α * (∫ z, tail z)
  let M := ‖L.symm.toContinuousLinearMap‖ * c
  refine ⟨max 1 M, le_max_left _ _, fun a A _ hA h x => ?_⟩
  have hi : (∫ z, major α x z) = c := by
    unfold major
    rw [integral_add (kernelNear_integrable ha hb 1)
      ((tail_integrable.comp_sub_left (L x)).const_mul _), integral_const_mul,
      integral_sub_left_eq_self tail volume (L x)]
  refine (L.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    ((major_integrable ha hb x).const_mul A) (.of_forall (major_bound ha hb h x)))
    (norm_nonneg _)) ?_
  rw [integral_const_mul, hi, mul_comm A, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA

end Gsqg.Plane.Local
