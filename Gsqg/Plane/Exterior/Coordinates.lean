module

public import Gsqg.Plane.Exterior.Basic
public import Gsqg.Plane.Increments
public import Gsqg.Plane.Local.ToSolves
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Centered velocities in product coordinates

The scalar kernel is integrated with Euclidean volume. Trajectories
use the maximum norm in product coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Exterior

open Local

theorem norm_L_lower (x : Point) : ‖x‖ ≤ ‖L x‖ := by
  have h := (Q_bounds x).1
  rw [Q_eq] at h
  nlinarith [norm_nonneg x, norm_nonneg (L x)]

theorem norm_L_upper (x : Point) : ‖L x‖ ≤ 2 * ‖x‖ := by
  have h := (Q_bounds x).2
  rw [Q_eq] at h
  nlinarith [norm_nonneg x, norm_nonneg (L x)]

theorem norm_L_symm (x : E) : ‖L.symm x‖ ≤ ‖x‖ := by
  simpa only [L.apply_symm_apply] using norm_L_lower (L.symm x)

theorem opNorm_L : ‖L.toContinuousLinearMap‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two norm_L_upper

theorem opNorm_L_symm : ‖L.symm.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_L_symm x

/-- An endomorphism in product coordinates. -/
def inChart (v : E → E) : Point → Point := L.symm ∘ v ∘ L

def inChartD (B : E →L[ℝ] E) : Point →L[ℝ] Point :=
  L.symm.toContinuousLinearMap.comp (B.comp L.toContinuousLinearMap)

theorem inChartD_bound (B : E →L[ℝ] E) : ‖inChartD B‖ ≤ 2 * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖L.symm (B (L x))‖ ≤ _
  exact (norm_L_symm _).trans (((B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_L_upper x) (norm_nonneg _))).trans_eq (by ring))

theorem inChartD_sub (A B : E →L[ℝ] E) :
    inChartD A - inChartD B = inChartD (A - B) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change L.symm (A (L x)) - L.symm (B (L x)) = L.symm (A (L x) - B (L x))
  rw [map_sub]

theorem continuous_inChartD : Continuous inChartD := by
  unfold inChartD
  fun_prop

theorem inChart_deriv {v : E → E} {z : Point} {B : E →L[ℝ] E}
    (hd : HasFDerivAt v B (L z)) : HasFDerivAt (inChart v) (inChartD B) z :=
  L.symm.hasFDerivAt.comp z (hd.comp z L.hasFDerivAt)

theorem inChart_smooth {v : E → E} {z : Point} (hd : ContDiffAt ℝ ∞ v (L z)) :
    ContDiffAt ℝ ∞ (inChart v) z :=
  L.symm.contDiff.contDiffAt.comp z (hd.comp z L.contDiff.contDiffAt)

theorem inChart_iterated (v : E → E) (z : Point) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (inChart v) z‖ ≤
      ‖iteratedFDeriv ℝ n v (L z)‖ * 2 ^ n := by
  have h := L.iteratedFDerivWithin_comp_right v uniqueDiffOn_univ (mem_univ (L z)) n
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [inChart, L.symm.iteratedFDeriv_comp_left, h]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) opNorm_L_symm).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) opNorm_L _) (norm_nonneg _)

/-- A plane velocity with its value at zero removed. -/
def inc (α : ℝ) (a : E → ℝ) : Point → Point := inChart (centeredVelocity α a)

@[simp] theorem inc_zero (α : ℝ) (a : E → ℝ) : inc α a 0 = 0 := by
  simp [inc, inChart]

theorem inc_add {α : ℝ} (ha : 0 < α) (hu : α < 1)
    {a b : E → ℝ} (hma : Measurable a) (hmb : Measurable b)
    {M N : ℝ} (hba : ∀ y, ‖a y‖ ≤ M) (hbb : ∀ y, ‖b y‖ ≤ N) :
    inc α (a+b) = inc α a + inc α b := by
  funext x
  simp only [inc, inChart, centeredVelocity, Function.comp_apply, Pi.add_apply, add_smul]
  rw [integral_add (smul_kernelIncrement_integrable ha hu hma hba (L x) 0)
    (smul_kernelIncrement_integrable ha hu hmb hbb (L x) 0), map_add]

theorem inc_const_add {α : ℝ} (ha : 0 < α) (hu : α < 1)
    {a : E → ℝ} (hma : Measurable a) {M : ℝ} (hba : ∀ y, ‖a y‖ ≤ M) (c : ℝ) :
    inc α (fun y => a y + c) = inc α a := by
  rw [inc, centeredVelocity_add_const ha hu hma hba c]
  rfl

theorem inc_data {α : ℝ} (ha : 0 < α) (hu : α < 1) (f : Data) (x : Point) :
    inc α f x = K α (pull f) x - K α (pull f) 0 := by
  simp only [inc, inChart, Function.comp_apply, centeredVelocity_schwartz ha hu,
    K_pull, map_sub, map_zero]

theorem inc_of_solution {α T t : ℝ} (ha : 0 < α) (hu : α < 1)
    {f : Data} {θ : ScalarPath} {u : VectorPath} (h : Solves α f T θ u)
    (ht : t ∈ Icc 0 T) (hzero : pullVelocity u t 0 = 0) :
    inc α (θ t) = pullVelocity u t := by
  funext x
  rw [inc_data ha hu, ← pullVelocity_eq h ht, hzero, sub_zero]

theorem inChart_lip {v : E → E} {M : ℝ} (hp : 0 ≤ M)
    (h : ∀ x y, ‖v x - v y‖ ≤ M * ‖x-y‖) (x y : Point) :
    ‖inChart v x - inChart v y‖ ≤ 2 * M * ‖x-y‖ := by
  change ‖L.symm (v (L x)) - L.symm (v (L y))‖ ≤ _
  rw [← map_sub]
  refine (norm_L_symm _).trans ((h _ _).trans ?_)
  rw [← map_sub]
  exact (mul_le_mul_of_nonneg_left (norm_L_upper _) hp).trans_eq (by ring)

end Gsqg.Plane.Exterior
