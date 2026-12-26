module

public import Gsqg.Plane.Local.GradientControl
public import Gsqg.Plane.Local.GradientPowers
public import Gsqg.Plane.Local.Conservation
public import Gsqg.Plane.IncrementDerivative

/-!
# Planar continuation and divergence of the gradient integral

The velocity bound uses the conserved mass of the absolute value and
the conserved amplitude. Its spatial derivative only uses the amplitude
and the instantaneous gradient. At a finite maximal time the integral
of every power of the gradient at least `α` diverges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Gsqg.Plane.Local

variable {α S T t q B : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- The factor of two accounts for transferring the spatial derivative
back to product coordinates. -/
def stretch (α : ℝ) (f : Data) : ℝ :=
  2 * (gradientConstant α * (SchwartzMap.seminorm ℝ 0 0 f) ^ (1 - α))

theorem stretch_nonneg (ha : 0 < α) (hb : α < 1) (f : Data) : 0 ≤ stretch α f :=
  mul_nonneg zero_le_two (mul_nonneg (gradientConstant_nonneg ha hb)
    (Real.rpow_nonneg (apply_nonneg _ _) _))

theorem stretch_conserved (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) : stretch α (θ t) = stretch α f := by
  rw [stretch,stretch,(scalar_rearranged ha hb h ht).seminorm_eq]

theorem physical_derivative (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (x : Point) :
    ‖fderiv ℝ (pullVelocity u t) x‖ ≤ stretch α f * grad (θ t) ^ α := by
  rw [← stretch_conserved ha hb h ht, stretch, mul_assoc 2]
  unfold pullVelocity
  rw [(h.law t ht).eq_velocity]
  apply pullVelocity_deriv_bound (velocity_smooth ha hb _)
  · exact mul_nonneg (mul_nonneg (gradientConstant_nonneg ha hb)
      (Real.rpow_nonneg (apply_nonneg _ _) _)) (Real.rpow_nonneg (grad_nonneg _) _)
  exact norm_fderiv_velocity_le_interpolation ha hb _ ((θ t).norm_le_seminorm ℝ)
    (norm_fderiv_le_grad _)

/-- Uniform bounds on the real integrals over shorter intervals suffice.
Each of these integrals is over a compact regular interval. -/
theorem continue_of_gradient_bound (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u)
    (hB : ∀ S : ℝ, 0 < S → S < T → (∫ t in (0:ℝ)..S, grad (θ t) ^ α) ≤ B) :
    ∃ R, T < R ∧ ExistsThrough α f R := by
  refine continue_of_gradient_control ha hb hT h ha.le (datumSize_nonneg ha hb f)
    (stretch_nonneg ha hb f) ?_ hB
  intro S hS hst
  have h' := h S hS hst
  obtain ⟨hv,hu,_⟩ := velocity_bounds ha hb h'
  exact ⟨hv,hu,fun _ ht => physical_derivative ha hb h' ht⟩

/-- A finite extended integral of any power at least `α` suffices for
strict continuation as a classical Schwartz solution. -/
theorem continue_of_finite_gradient_power (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (hq : α ≤ q)
    (hf : (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) ≠ ⊤) :
    ∃ R, T < R ∧ ExistsThrough α f R :=
  continue_of_gradient_bound ha hb hT h (fun S hS hst =>
    grad_integral_mono_power ha.le hq hT.le hS.le hst.le (h S hS hst).decay hf)

theorem continue_of_finite_gradient (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u)
    (hf : (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) ≠ ⊤) :
    ∃ R, T < R ∧ ExistsThrough α f R := by
  apply continue_of_finite_gradient_power ha hb hT h hb.le
  simpa only [ENNReal.rpow_one] using hf

theorem unbounded_gradient_integral (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T) (B : ℝ) :
    ∃ S : ℝ, 0 < S ∧ S < T ∧ B < ∫ t in (0:ℝ)..S, grad (θ t) ^ α := by
  by_contra! hB
  exact no_continuation h he (continue_of_gradient_bound ha hb hT (regular_before h hT he) hB)

/-- Critical and supercritical gradient powers diverge at a finite
maximal time. -/
theorem gradient_power_blowup (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T) (hq : α ≤ q) :
    (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) = ⊤ :=
  gradient_power_diverges ha.le hq hT (fun S hS hst => (regular_before h hT he S hS hst).decay)
    (unbounded_gradient_integral ha hb hT h he)

theorem gradient_blowup (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T) :
    (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) = ⊤ :=
  gradient_diverges ha.le hb.le hT (fun S hS hst => (regular_before h hT he S hS hst).decay)
    (unbounded_gradient_integral ha hb hT h he)

/-- The version with the maximum time supplied directly as an extended
number uses the same path as in `Maximal`. -/
theorem gradient_blowup_of_finite (ha : 0 < α) (hb : α < 1)
    (h : Maximal α f θ u) (he : lifetime α f < ⊤) :
    (∫⁻ t in Ico 0 (lifetime α f).toReal, Amplitude.gradSup (θ t)) = ⊤ :=
  gradient_blowup ha hb (ENNReal.toReal_pos h.positive.ne' he.ne) h
    (ENNReal.ofReal_toReal he.ne).symm

end Gsqg.Plane.Local
