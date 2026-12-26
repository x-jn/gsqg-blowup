module

public import Gsqg.Plane.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# All derivative orders of the planar kernel

The identity `D ‖x‖^q = q ‖x‖^(q-2) ⟪x, ·⟫` closes an induction for
negative radial powers. A single budget `A ≥ exp 1 * (2n - q)` works
at every lower order after one differentiation. Summing the Leibniz
estimate costs a factor of at most `exp 1` when extracting `A^n`.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace Gsqg.Plane

variable {α q A : ℝ} {x : E} {n : ℕ}

theorem hasFDerivAt_norm_rpow (q : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖ ^ q)
      (q • (‖x‖ ^ (q - 2) • innerSL ℝ x)) x := by
  have hf := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := q / 2) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  have he : (fun y : E => (‖y‖ ^ 2 : ℝ) ^ (q / 2)) = fun y => ‖y‖ ^ q := by
    funext y
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), show 2 * (q / 2) = q by ring]
  rw [he, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
    show 2 * (q / 2 - 1) = q - 2 by ring, two_smul, smul_add, ← add_smul] at hf
  rw [smul_smul]
  convert hf using 2
  ring

private theorem radial_smooth (q : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E => ‖y‖ ^ q) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x :=
    ContDiffAt.norm ℝ (contDiffAt_id : ContDiffAt ℝ ∞ (id : E → E) x) hx
  exact hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

private theorem linear_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n L x‖ ≤ ‖x‖ ^ (1 - (n : ℝ)) := by
  match n with
  | 0 =>
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one]
    exact (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  | 1 =>
    simp only [norm_iteratedFDeriv_one, L.fderiv, Nat.cast_one, sub_self, Real.rpow_zero, hL]
  | n + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _

private theorem radial_linear_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (hx : x ≠ 0) (hA : 0 < A)
    (h : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y : E => ‖y‖ ^ q) x‖ ≤
      A ^ i * ‖x‖ ^ (q - (i : ℝ))) :
    ‖iteratedFDeriv ℝ n (fun y : E => ‖y‖ ^ q • L y) x‖ ≤
      (A + 1) ^ n * ‖x‖ ^ (q + 1 - (n : ℝ)) := by
  have hs : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hm : x ∈ ({0}ᶜ : Set E) := hx
  have hf : ContDiffOn ℝ ∞ (fun y : E => ‖y‖ ^ q) ({0}ᶜ : Set E) :=
    fun _ hy => (radial_smooth _ hy).contDiffWithinAt
  have hl := norm_iteratedFDerivWithin_smul_le hf L.contDiff.contDiffOn
    hs.uniqueDiffOn hm (n := n) (by simp)
  rw [iteratedFDerivWithin_of_isOpen n hs hm] at hl
  refine hl.trans ?_
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i hs hm, iteratedFDerivWithin_of_isOpen (n - i) hs hm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h i hin) (Nat.cast_nonneg _))
    (linear_bound L hL x (n - i)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Nat.cast_sub hin, one_pow]
  have he : ‖x‖ ^ (q + 1 - (n : ℝ)) = ‖x‖ ^ (q - (i : ℝ)) * ‖x‖ ^ (1 - (n - (i : ℝ))) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  rw [he]
  ring

private theorem add_one_pow_le_exp (hA : 0 < A) (hn : n ≤ A) :
    (A + 1) ^ n ≤ Real.exp 1 * A ^ n := by
  have he : A + 1 ≤ Real.exp (1 / A) * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hA.le)
    rw [add_mul, div_mul_cancel₀ _ hA.ne', one_mul, add_comm]
  refine (pow_le_pow_left₀ (by positivity) he n).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul, ← mul_div_assoc, mul_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((div_le_one hA).mpr hn))
    (by positivity)

/-- The estimate is uniform when differentiating a shifted exponent
`q - 2` up to order `n - 1`. -/
theorem norm_iteratedFDeriv_radial_le (hx : x ≠ 0) (hq : q ≤ 0) (hA : 0 < A)
    (hB : (2 * (n : ℝ) - q) * Real.exp 1 ≤ A) :
    ‖iteratedFDeriv ℝ n (fun y : E => ‖y‖ ^ q) x‖ ≤ A ^ n * ‖x‖ ^ (q - (n : ℝ)) := by
  induction n using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, sub_zero,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    | succ n =>
      rw [Nat.cast_succ] at hB
      have he : fderiv ℝ (fun y : E => ‖y‖ ^ q) =ᶠ[𝓝 x]
          fun y => q • (‖y‖ ^ (q - 2) • innerSL ℝ y) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set E) from hx)]
          with y hy
        exact (hasFDerivAt_norm_rpow q hy).fderiv
      have hd : ContDiffAt ℝ n (fun y : E => ‖y‖ ^ (q - 2) • innerSL ℝ y) x :=
        ((radial_smooth _ hx).smul (innerSL ℝ (E := E)).contDiff.contDiffAt).of_le (by simp)
      have hprev (i : ℕ) (hi : i ≤ n) :
          ‖iteratedFDeriv ℝ i (fun y : E => ‖y‖ ^ (q - 2)) x‖ ≤
            A ^ i * ‖x‖ ^ (q - 2 - (i : ℝ)) := by
        apply ih i (Nat.lt_succ_of_le hi) (by linarith)
        exact (mul_le_mul_of_nonneg_right
          (show 2 * (i : ℝ) - (q - 2) ≤ 2 * ((n : ℝ) + 1) - q by
            have : (i : ℝ) ≤ n := by exact_mod_cast hi
            linarith)
          (Real.exp_pos _).le).trans hB
      have hu := radial_linear_bound (innerSL ℝ (E := E)) (norm_innerSL_le ℝ) hx hA hprev
      have h1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hn : (n : ℝ) ≤ A := by
        refine le_trans ?_ hB
        refine le_trans ?_ (le_mul_of_one_le_right (by linarith : 0 ≤ 2 * ((n : ℝ) + 1) - q) h1)
        linarith
      have hb : -q * Real.exp 1 ≤ A :=
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans hB
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).eq_of_nhds,
        iteratedFDeriv_const_smul_apply' hd, norm_smul, Real.norm_eq_abs, abs_of_nonpos hq,
        Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
        (add_one_pow_le_exp hA hn) (by positivity))) (neg_nonneg.mpr hq)).trans ?_
      rw [show q - 2 + 1 - (n : ℝ) = q - (n + 1 : ℝ) by ring, mul_assoc (Real.exp 1), ← mul_assoc,
        pow_succ', mul_assoc A]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

private theorem norm_iteratedFDeriv_kernel_aux (ha : 0 < α) (hu : α < 1)
    (n : ℕ) (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ n (kernel α) x‖ ≤
      α * rieszConstant α * (3 * Real.exp 1 * ((n : ℝ) + 1) + 1) ^ n *
        ‖x‖ ^ (-(1 + α + n)) := by
  let A := 3 * Real.exp 1 * ((n : ℝ) + 1)
  have hA : 0 < A := by unfold A; positivity
  have hf (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun y : E => ‖y‖ ^ (-2 - α)) x‖ ≤
        A ^ i * ‖x‖ ^ (-2 - α - (i : ℝ)) := by
    apply norm_iteratedFDeriv_radial_le hx (by linarith) hA
    have h : (i : ℝ) ≤ n := by exact_mod_cast hi
    unfold A
    rw [mul_right_comm 3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hL : ‖rotLI.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      change ‖rot z‖ ≤ _
      rw [norm_rot, one_mul]
  have hl := radial_linear_bound rotLI.toContinuousLinearMap hL hx hA hf
  have hd : ContDiffAt ℝ n
      (fun y : E => ‖y‖ ^ (-2 - α) • rotLI.toContinuousLinearMap y) x :=
    ((radial_smooth _ hx).smul rotLI.toContinuousLinearMap.contDiff.contDiffAt).of_le (by simp)
  have he : kernel α = fun y =>
      (-α * rieszConstant α) • (‖y‖ ^ (-2 - α) • rotLI.toContinuousLinearMap y) := by
    funext y
    rw [smul_smul]
    rfl
  rw [he, iteratedFDeriv_const_smul_apply' hd, norm_smul, norm_mul, norm_neg,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (rieszConstant_pos ha hu).le,
    mul_assoc (α * rieszConstant α)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos ha (rieszConstant_pos ha hu)).le
  rw [show -2 - α + 1 - (n : ℝ) = -(1 + α + n) by ring] at hl
  exact hl

/-- A single positive constant for every order of the velocity kernel. -/
def kernelDerivativeConstant (α : ℝ) : ℝ :=
  max (α * rieszConstant α * Real.exp 1) ((3 * Real.exp 1 + 1) * Real.exp 1)

theorem kernelDerivativeConstant_pos (α : ℝ) : 0 < kernelDerivativeConstant α := by
  unfold kernelDerivativeConstant
  exact lt_max_of_lt_right (by positivity)

private theorem factorial_bound (ha : 0 < α) (hu : α < 1) (n : ℕ) :
    α * rieszConstant α * (3 * Real.exp 1 * ((n : ℝ) + 1) + 1) ^ n ≤
    kernelDerivativeConstant α ^ (n + 1) * n.factorial := by
  have hc := rieszConstant_pos ha hu
  have he : ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * Real.exp 1 ^ n * n.factorial := by
    have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp ((n : ℝ) + 1) (by positivity) n)
    rw [Real.exp_add, show Real.exp (n : ℝ) = Real.exp 1 ^ n by
      rw [← Real.exp_natCast_mul, mul_one], mul_comm (Real.exp 1 ^ n)] at h
    exact h
  calc
    _ ≤ α * rieszConstant α * ((3 * Real.exp 1 + 1) * ((n : ℝ) + 1)) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos ha hc).le
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ ≤ α * rieszConstant α *
        ((3 * Real.exp 1 + 1) ^ n * (Real.exp 1 * Real.exp 1 ^ n * n.factorial)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_pos ha hc).le
    _ = α * rieszConstant α * Real.exp 1 *
        ((3 * Real.exp 1 + 1) * Real.exp 1) ^ n * n.factorial := by
      rw [mul_pow]
      ring
    _ ≤ _ := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity)
        (kernelDerivativeConstant_pos α).le) (by positivity)

theorem norm_iteratedFDeriv_kernel_le (ha : 0 < α) (hu : α < 1) (n : ℕ) (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ n (kernel α) x‖ ≤
      kernelDerivativeConstant α ^ (n + 1) * n.factorial * ‖x‖ ^ (-(1 + α + n)) :=
  (norm_iteratedFDeriv_kernel_aux ha hu n hx).trans
    (mul_le_mul_of_nonneg_right (factorial_bound ha hu n) (by positivity))

theorem exists_kernelDerivative_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (z : E), z ≠ 0 →
      ‖iteratedFDeriv ℝ n (kernel α) z‖ ≤ C ^ (n + 1) * n.factorial * ‖z‖ ^ (-(1 + α + n)) :=
  ⟨_, kernelDerivativeConstant_pos α, fun n _ => norm_iteratedFDeriv_kernel_le ha hu n⟩

end Gsqg.Plane
