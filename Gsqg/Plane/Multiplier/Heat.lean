module

public import Gsqg.Plane.Kernel
public import Gsqg.HeatKernel

/-!
# The planar heat multiplier at continuous frequencies

The Gaussian has mass one for Lebesgue measure. In these lemmas `ζ` is
measured in cycles per unit length, so the energy is `‖(2π) • ζ‖²`.
The Mellin integrals in time are taken over the entire positive half-line.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Real FourierTransform RealInnerProductSpace

namespace Gsqg.Plane.Multiplier

variable {α t : ℝ}

def heat (t : ℝ) (z : E) : ℝ :=
  (4 * π * t)⁻¹ * Real.exp (-(‖z‖ ^ 2 / (4 * t)))

def response (t : ℝ) (ζ : E) : ℝ :=
  Real.exp (-(‖(2 * π) • ζ‖ ^ 2 * t))

def weight (α t : ℝ) : ℝ :=
  (Real.Gamma (1 - α / 2))⁻¹ * t ^ (-α / 2)

def potentialKernel (α : ℝ) (z : E) : ℝ := rieszConstant α * ‖z‖ ^ (-α)

def potentialSymbol (α : ℝ) (ζ : E) : ℝ := ‖(2 * π) • ζ‖ ^ (α - 2)

theorem coefficient_eq (α : ℝ) : HeatKernel.coefficient α = rieszConstant α := by
  rw [HeatKernel.coefficient, rieszConstant,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
    ← Real.rpow_mul zero_le_two, show 2 * (α / 2 - 1) = α - 2 by ring]

theorem heat_weight_nonneg (hu : α < 1) (ht : 0 < t) (z : E) :
    0 ≤ weight α t * heat t z := by
  have hp := Real.Gamma_pos_of_pos (show 0 < 1 - α / 2 by linarith)
  unfold weight heat
  positivity

theorem response_weight_nonneg (hu : α < 1) (ht : 0 < t) (ζ : E) :
    0 ≤ weight α t * response t ζ := by
  have hp := Real.Gamma_pos_of_pos (show 0 < 1 - α / 2 by linarith)
  unfold weight response
  positivity

theorem heat_time_integral (ha : 0 < α) {z : E} (hz : z ≠ 0) :
    IntegrableOn (fun t => weight α t * heat t z) (Ioi 0) ∧
    (∫ t in Ioi 0, weight α t * heat t z) = potentialKernel α z := by
  let p : Gsqg.Point := (‖z‖, 0)
  have hp : p ≠ 0 := fun h => (norm_ne_zero_iff.mpr hz) (congrArg Prod.fst h)
  have he : Gsqg.Kernel.radius p = ‖z‖ := by
    simp [p, Gsqg.Kernel.radius, Real.sqrt_sq (norm_nonneg z)]
  have ht : ∀ t, HeatKernel.heat t p = heat t z := by
    intro t
    rw [HeatKernel.heat, he, heat]
  obtain ⟨hi,h⟩ := HeatKernel.planar_potential ha hp
  simp only [ht, he, coefficient_eq] at hi h
  simp only [weight, mul_assoc]
  exact ⟨hi.integrable.const_mul _, (integral_const_mul _ _).trans h⟩

theorem response_time_integral (hu : α < 1) {ζ : E} (hz : ζ ≠ 0) :
    IntegrableOn (fun t => weight α t * response t ζ) (Ioi 0) ∧
    (∫ t in Ioi 0, weight α t * response t ζ) = potentialSymbol α ζ := by
  have hζ := norm_pos_iff.mpr (smul_ne_zero Real.two_pi_pos.ne' hz)
  obtain ⟨hi,h⟩ := HeatKernel.fractional_power hu (sq_pos_of_pos hζ)
  rw [← Real.rpow_natCast_mul hζ.le, Nat.cast_ofNat, show 2 * (-1 + α / 2) = α - 2 by ring] at h
  simp only [weight, response, mul_assoc]
  exact ⟨hi.integrable.const_mul _, (integral_const_mul _ _).trans h⟩

private theorem heat_as_complex (t : ℝ) :
    (fun z => (heat t z : ℂ)) =
      fun z => (↑((4 * π * t)⁻¹ : ℝ) : ℂ) *
        Complex.exp (- (↑((4 * t)⁻¹ : ℝ) : ℂ) * ‖z‖ ^ 2) := by
  funext z
  rw [heat, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

theorem heat_integrable (ht : 0 < t) : Integrable (fun z => (heat t z : ℂ)) := by
  have hp : 0 < (↑((4 * t)⁻¹ : ℝ) : ℂ).re := by simp; positivity
  rw [heat_as_complex]
  apply Integrable.const_mul
  simpa only [zero_mul, add_zero] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hp 0 (0 : E)

private theorem fourier_const_mul (c : ℂ) (f : E → ℂ) (ζ : E) :
    𝓕 (fun z => c * f z) ζ = c * 𝓕 f ζ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem fourier_heat (ht : 0 < t) (ζ : E) :
    𝓕 (fun z => (heat t z : ℂ)) ζ = (response t ζ : ℂ) := by
  have hp : 0 < (↑((4 * t)⁻¹ : ℝ) : ℂ).re := by simp; positivity
  rw [heat_as_complex, fourier_const_mul, fourier_gaussian_innerProductSpace hp,
    finrank_euclideanSpace_fin, Nat.cast_ofNat, show (2 : ℂ) / 2 = 1 by norm_num,
    Complex.cpow_one, ← mul_assoc]
  have hc : (↑((4 * π * t)⁻¹ : ℝ) : ℂ) * ((π : ℂ) / ↑((4 * t)⁻¹ : ℝ)) = 1 := by
    rw [Complex.ofReal_inv, Complex.ofReal_inv, div_inv_eq_mul, ← Complex.ofReal_mul,
      show π * (4 * t) = 4 * π * t by ring, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (by positivity))]
  rw [hc, one_mul, response, Complex.ofReal_exp, norm_smul,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  congr 1
  push_cast
  rw [div_inv_eq_mul]
  ring

open Real in
theorem heat_pairing (ht : 0 < t) {a : E → ℂ} (ha : Integrable a) :
    (∫ z, heat t z • 𝓕 a z) = ∫ ζ, response t ζ • a ζ := by
  have h := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner (heat_integrable ht) ha).symm
  have he : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm x y
  rw [he] at h
  change (∫ z, (heat t z : ℂ) • 𝓕 a z) =
    ∫ ζ, 𝓕 (fun z => (heat t z : ℂ)) ζ • a ζ at h
  simpa only [fourier_heat ht, Complex.coe_smul] using h

end Gsqg.Plane.Multiplier
