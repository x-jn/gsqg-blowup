module

public import Gsqg.ModeScale

@[expose] public section

/-!
# The two unstable rank-one projections

Use a signed real parameter τ. Its negative gives the other projection in
(fr:proj). The Hilbert product norm is essential for the exact formula in
Lemma 2.8(iii).
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace

namespace Gsqg.WeightedProjection

open Weighted ModeScale

variable (F : Front) (p : H F × H F) (τ : ℝ)

/-- The Riesz representative of the numerator of the coefficient. -/
def probe : Pair F := WithLp.toLp 2 ((τ : ℂ) • p.2, Complex.I • p.1)

def coeff : Pair F →L[ℂ] ℂ := (2 * (τ : ℂ))⁻¹ • innerSL ℂ (probe F p τ)

def proj : Pair F →L[ℂ] Pair F :=
  (2 * (τ : ℂ))⁻¹ • rankOne ℂ (eigenmode F p τ Complex.I) (probe F p τ)

def projZero : Pair F →L[ℂ] Pair F := 1 - proj F p τ - proj F p (-τ)

theorem coeff_apply (X : Pair F) :
    coeff F p τ X = ((τ : ℂ) * ⟪p.2, X.fst⟫_ℂ - Complex.I * ⟪p.1, X.snd⟫_ℂ) /
      (2 * (τ : ℂ)) := by
  change (2 * (τ : ℂ))⁻¹ * ⟪probe F p τ, X⟫_ℂ = _
  rw [WithLp.prod_inner_apply]
  change (2 * (τ : ℂ))⁻¹ *
    (⟪(τ : ℂ) • p.2, X.fst⟫_ℂ + ⟪Complex.I • p.1, X.snd⟫_ℂ) = _
  rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem proj_apply (X : Pair F) :
    proj F p τ X = coeff F p τ X • eigenmode F p τ Complex.I := by
  change (2 * (τ : ℂ))⁻¹ • (⟪probe F p τ, X⟫_ℂ • eigenmode F p τ Complex.I) = _
  rw [smul_smul]
  rfl

theorem probe_sq : ‖probe F p τ‖ ^ 2 = ‖p.1‖ ^ 2 + τ ^ 2 * ‖p.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(τ : ℂ) • p.2‖ ^ 2 + ‖Complex.I • p.1‖ ^ 2 = _
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, add_comm]

theorem proj_norm :
    ‖proj F p τ‖ = (‖p.1‖ ^ 2 + τ ^ 2 * ‖p.2‖ ^ 2) / (2 * |τ|) := by
  have he : ‖probe F p τ‖ = ‖eigenmode F p τ Complex.I‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [probe_sq, eigenmode_sq Complex.norm_I]
  rw [proj, norm_smul, norm_rankOne, he, ← sq, eigenmode_sq Complex.norm_I, norm_inv,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num, div_eq_mul_inv, mul_comm]

end Gsqg.WeightedProjection
