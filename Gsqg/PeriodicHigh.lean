module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Isolation of the two multipliers in the resonance example after Lemma 4.1

Instead of a spectral mapping argument, compare the actual group on a
pair of initial vectors to one rotation. A small defect in the two
generator identities gives an operator-norm estimate over the full period,
uniformly in the underlying Hilbert space. The estimate is stated for
Banach spaces since the two real coordinates have the product norm.
-/

noncomputable section
namespace Gsqg.PeriodicHigh
open Set
open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A P U : E →L[ℝ] E} {K T B ω c : ℝ}

def rotation (ω : ℝ) (x z : E) (t : ℝ) :=
  cos (ω*t) • x + sin (ω*t) • z

def defect (A : E →L[ℝ] E) (ω : ℝ) (x z : E) :=
  ‖A x - ω • z‖ + ‖A z + ω • x‖

theorem defect_nonneg (A : E →L[ℝ] E) (ω : ℝ) (x z : E) : 0 ≤ defect A ω x z :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

def forcing (A : E →L[ℝ] E) (ω : ℝ) (x z : E) (t : ℝ) :=
  cos (ω*t) • (A x - ω • z) + sin (ω*t) • (A z + ω • x)

theorem forcing_le (A : E →L[ℝ] E) (ω : ℝ) (x z : E) (t : ℝ) :
    ‖forcing A ω x z t‖ ≤ defect A ω x z := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

def error (A : E →L[ℝ] E) (ω : ℝ) (x z : E) (t : ℝ) :=
  NormedSpace.exp (t • A) x - rotation ω x z t

variable [CompleteSpace E]

theorem error_deriv (A : E →L[ℝ] E) (ω : ℝ) (x z : E) (t : ℝ) :
    HasDerivAt (error A ω x z) (A (error A ω x z t) + forcing A ω x z t) t := by
  have he := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
  have hd := (hasDerivAt_id' t).const_mul ω
  have hr := (hd.cos.smul_const x).add (hd.sin.smul_const z)
  change HasDerivAt _ (A (NormedSpace.exp (t • A) x) + NormedSpace.exp (t • A) 0) t at he
  refine (he.sub hr).congr_deriv ?_
  simp only [error,rotation,forcing,map_sub,map_add,map_smul,map_zero,add_zero,
    mul_one]
  module

def gain (K B : ℝ) : ℝ := (Real.exp (K*B) - 1) / K

theorem gain_nonneg (hK : 0 < K) (hB : 0 ≤ B) : 0 ≤ gain K B :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le hB))) hK.le

theorem comparison (hK : 0 < K) (hA : ‖A‖ ≤ K) (ht : T ∈ Icc 0 B)
    (ω : ℝ) (x z : E) : ‖error A ω x z T‖ ≤ gain K B * defect A ω x z := by
  let e := error A ω x z
  have hd := error_deriv A ω x z
  have he (t : ℝ) (_ : t ∈ Ico 0 B) :
      ‖A (e t) + forcing A ω x z t‖ ≤ K * ‖e t‖ + defect A ω x z :=
    (norm_add_le _ _).trans (add_le_add
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
      (forcing_le _ _ _ _ _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := e) (δ := 0) (f' := fun t => A (e t) + forcing A ω x z t)
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => (hd t).hasDerivWithinAt)
    (by simp [e,error,rotation]) he T ht
  rw [sub_zero] at hg
  refine hg.trans ((gronwallBound_mono le_rfl (defect_nonneg A ω x z) hK.le ht.2).trans_eq ?_)
  rw [gronwallBound_of_K_ne_0 hK.ne',gain]
  ring

theorem revolution (hK : 0 < K) (hA : ‖A‖ ≤ K) (ht : T ∈ Icc 0 B)
    (hω : ω*T = 2*π) (x z : E) :
    ‖NormedSpace.exp (T • A) x - x‖ ≤ gain K B * defect A ω x z := by
  simpa only [error, rotation, hω, Real.cos_two_pi, Real.sin_two_pi,
    one_smul, zero_smul,add_zero] using comparison hK hA ht ω x z

theorem high (hK : 0 < K) (hA : ‖A‖ ≤ K) (ht : T ∈ Icc 0 B)
    (hω : ω*T = 2*π) (hc : 0 ≤ c)
    (he : ∀ x : E, ∃ z, defect A ω ((1-P) x) z ≤ c*‖x‖) :
    ‖(NormedSpace.exp (T • A) - 1) * (1-P)‖ ≤ gain K B * c := by
  have hg := gain_nonneg hK (ht.1.trans ht.2)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hg hc)
  intro x
  obtain ⟨z,hz⟩ := he x
  rw [mul_assoc]
  exact (revolution hK hA ht hω _ z).trans (mul_le_mul_of_nonneg_left hz hg)

omit [CompleteSpace E] in
theorem shift (hP : U * P = -P) :
    U + 1 + (2:ℝ) • P - (2:ℝ) • (1 : E →L[ℝ] E) = (U - 1) * (1-P) := by
  rw [mul_sub,mul_one,sub_mul,hP,one_mul]
  module

theorem unit (hP : U * P = -P) (h : ‖(U-1)*(1-P)‖ < 1) :
    IsUnit (U + 1 + (2:ℝ) • P) := by
  let X := (U-1)*(1-P)
  have hh : ‖(-1/2:ℝ) • X‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    unfold X
    linarith
  have hu := isUnit_one_sub_of_norm_lt_one hh
  have he := (isUnit_iff_ne_zero.mpr (show (2:ℝ) ≠ 0 by norm_num)).map
    (algebraMap ℝ (E →L[ℝ] E))
  convert he.mul hu using 1
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    show X = _ from (shift hP).symm]
  module

end Gsqg.PeriodicHigh
