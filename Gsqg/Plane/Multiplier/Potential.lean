module

public import Gsqg.Plane.Multiplier.Pairing

/-!
# Pointwise inversion for the Riesz potential on the plane

We first modulate the Fourier transform, measured in cycles, and then
change variables to angular frequencies. The Jacobian introduces the
factor `(2π)⁻²` exactly once.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Real FourierTransform RealInnerProductSpace

namespace Gsqg.Plane.Multiplier

variable {α : ℝ}

theorem phase_inner (x ξ : E) : phase x ξ = Complex.exp ((⟪ξ,x⟫ : ℂ) * Complex.I) := by
  simp [phase, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The complex analogue of `Plane.fourier`. -/
def angular (f : SchwartzMap E ℂ) (ξ : E) : ℂ :=
  𝓕 f ((2 * π)⁻¹ • ξ)

theorem angular_complexify (f : Data) (ξ : E) :
    angular (complexify f) ξ = fourier f ξ := rfl

theorem norm_phase (x ξ : E) : ‖phase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_cycles (x ζ : E) :
    phase x ((2 * π) • ζ) = Complex.exp (↑(2 * π * ⟪ζ,x⟫) * Complex.I) := by
  rw [phase_inner, real_inner_smul_left]

theorem angular_cycles (f : SchwartzMap E ℂ) (ζ : E) :
    angular f ((2 * π) • ζ) = 𝓕 f ζ := by
  rw [angular, inv_smul_smul₀ Real.two_pi_pos.ne']

def packet (f : SchwartzMap E ℂ) (x ζ : E) : ℂ :=
  phase x ((2 * π) • ζ) * 𝓕 f ζ

theorem norm_packet (f : SchwartzMap E ℂ) (x ζ : E) : ‖packet f x ζ‖ = ‖𝓕 f ζ‖ := by
  rw [packet, norm_mul, norm_phase, one_mul]

theorem continuous_packet (f : SchwartzMap E ℂ) (x : E) : Continuous (packet f x) := by
  have hf := (𝓕 f).continuous
  unfold packet
  simp_rw [phase_inner]
  fun_prop

theorem packet_integrable (f : SchwartzMap E ℂ) (x : E) : Integrable (packet f x) :=
  ((𝓕 f).integrable (μ := volume)).norm.mono' (continuous_packet f x).aestronglyMeasurable
    (Eventually.of_forall fun ζ => (norm_packet f x ζ).le)

theorem fourier_packet (f : SchwartzMap E ℂ) (x : E) :
    𝓕 (packet f x) = fun z => f (x - z) := by
  funext z
  calc
    _ = 𝓕⁻ (𝓕 (f : E → ℂ)) (x - z) := by
      rw [Real.fourier_eq', Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards with ζ
      rw [packet, phase_cycles, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
        inner_sub_right]
      congr 2
      push_cast
      ring
    _ = _ := by
      exact congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) (x - z)

theorem angular_integral (f : SchwartzMap E ℂ) (ξ : E) :
    Integrable (fun z => Complex.exp (-(⟪z,ξ⟫ : ℂ) * Complex.I) * f z) ∧
    angular f ξ = ∫ z, Complex.exp (-(⟪z,ξ⟫ : ℂ) * Complex.I) * f z := by
  constructor
  · refine (f.integrable (μ := volume)).norm.mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [angular, SchwartzMap.fourier_coe, Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with z
    rw [smul_eq_mul, real_inner_smul_right,
      show -2 * π * ((2 * π)⁻¹ * ⟪z,ξ⟫) = -⟪z,ξ⟫ by field_simp [Real.pi_ne_zero],
      Complex.ofReal_neg]

theorem angular_inverse (f : SchwartzMap E ℂ) (x : E) :
    Integrable (fun ξ => phase x ξ * angular f ξ) ∧
    f x = ((2 * π) ^ 2 : ℝ)⁻¹ • ∫ ξ, phase x ξ * angular f ξ := by
  let G := fun ξ => phase x ξ * angular f ξ
  have he : (fun ζ => G ((2 * π) • ζ)) = packet f x := by
    funext ζ
    simp only [G, angular_cycles, packet]
  constructor
  · exact (integrable_comp_smul_iff volume G Real.two_pi_pos.ne').mp
      (he.symm ▸ packet_integrable f x)
  · have h := congrFun (fourier_packet f x) 0
    rw [Real.fourier_eq'] at h
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul, sub_zero] at h
    have he' := Measure.integral_comp_smul_of_nonneg volume G (2 * π)
      (hR := Real.two_pi_pos.le)
    rw [finrank_euclideanSpace_fin, he] at he'
    exact h.symm.trans he'

/-- Absolute convergence of both integral realizations for every observation point. -/
theorem potential_inverse (ha : 0 < α) (hu : α < 1) (f : SchwartzMap E ℂ) (x : E) :
    Integrable (fun z => potentialKernel α z • f (x - z)) ∧
    Integrable (fun ξ => ‖ξ‖ ^ (α - 2) • (phase x ξ * angular f ξ)) ∧
    (∫ z, potentialKernel α z • f (x - z)) =
      ((2 * π) ^ 2 : ℝ)⁻¹ • ∫ ξ, ‖ξ‖ ^ (α - 2) • (phase x ξ * angular f ξ) := by
  have h := riesz_pairing ha hu (g := fun z => f (x - z))
    (f.continuous.measurable.comp (measurable_const.sub measurable_id))
    ((f.integrable (μ := volume)).comp_sub_left x) (fun z => f.norm_le_seminorm ℝ _)
    (continuous_packet f x).measurable (packet_integrable f x)
    (fun ζ => (norm_packet f x ζ).trans_le ((𝓕 f).norm_le_seminorm ℝ _)) (fourier_packet f x)
  let G := fun ξ => ‖ξ‖ ^ (α - 2) • (phase x ξ * angular f ξ)
  have he : (fun ζ => G ((2 * π) • ζ)) =
      fun ζ => potentialSymbol α ζ • packet f x ζ := by
    funext ζ
    simp only [G, angular_cycles, packet, potentialSymbol]
  refine ⟨h.1, (integrable_comp_smul_iff volume G Real.two_pi_pos.ne').mp ?_,
    h.2.2.trans ?_⟩
  · rw [he]
    exact h.2.1
  · have he' := Measure.integral_comp_smul_of_nonneg volume G (2 * π)
      (hR := Real.two_pi_pos.le)
    rw [finrank_euclideanSpace_fin, he] at he'
    exact he'

end Gsqg.Plane.Multiplier
