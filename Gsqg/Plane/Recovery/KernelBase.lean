module

public import Gsqg.Plane.Local.Velocity
public import Gsqg.HeatCutoff

/-! # Normalization of the whole-plane kernel in product coordinates -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Real
namespace Gsqg.Plane.Recovery
open HeatAnalytic

theorem plane_potential (α : ℝ) {ρ : ℝ → ℝ} (hρ : ρ 0 = 1) :
    plane α = Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ 0) := by
  rw [plane]
  congr 1
  funext z
  simp [planePotential, Kernel.potential, hρ]

theorem plane_odd (α : ℝ) (z : Point) : plane α (-z) = -plane α z :=
  HeatCutoff.plane_odd α z

theorem radius_eq (z : Point) : Kernel.radius z = ‖Local.L z‖ := by
  rw [Kernel.radius, show z.1 ^ 2 + z.2 ^ 2 = ‖Local.L z‖ ^ 2 by
    have h := Local.Q_eq z
    unfold Local.Q at h
    linarith, Real.sqrt_sq (norm_nonneg _)]

theorem coefficient_eq (α : ℝ) : HeatKernel.coefficient α = rieszConstant α := by
  rw [HeatKernel.coefficient, rieszConstant, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    Nat.cast_ofNat, show 2 * (α/2-1) = α-2 by ring]

open HeatGradient in
theorem plane_gradient (α : ℝ) {z : Point} (hz : z ≠ 0) (v : Point) :
    fderiv ℝ (planePotential α) z v =
      (-α * rieszConstant α * ‖Local.L z‖ ^ (-2 - α)) * (z.1 * v.1 + z.2 * v.2) := by
  have hq (x : Point) : 4 * quadratic x = Kernel.radius x ^ 2 := by
    rw [quadratic]
    ring
  have hr := Kernel.radius_pos hz
  have he : planePotential α = fun x =>
      HeatKernel.coefficient α * (4 * quadratic x) ^ (-(α/2)) := by
    funext x
    rw [planePotential, hq, ← Real.rpow_natCast_mul
      (show 0 ≤ Kernel.radius x from Real.sqrt_nonneg _),
      Nat.cast_ofNat, show 2 * -(α/2) = -α by ring]
  have hp : 4 * quadratic z ≠ 0 := by rw [hq]; positivity
  have hd := ((((quadratic_derivative z).const_mul 4).rpow_const
    (p := -(α / 2)) (Or.inl hp)).const_mul (HeatKernel.coefficient α))
  rw [he, hd.fderiv, coefficient_eq, ← radius_eq]
  simp [dot_apply, hq]
  rw [← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat,
    show 2 * (-(α/2) - 1) = -2 - α by ring]
  ring

private theorem neg_eq {x : Point} (h : x = -x) : x = 0 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  ext <;> simp at h₁ h₂ ⊢ <;> linarith

theorem pointKernel_eq (α : ℝ) : Local.pointKernel α = plane α := by
  funext z
  rw [Local.pointKernel_eq]
  by_cases hz : z = 0
  · subst z
    have h := plane_odd α 0
    rw [neg_zero] at h
    simp [neg_eq h]
  rw [plane, Kernel.velocity, plane_gradient α hz, plane_gradient α hz]
  ext <;> simp

/-- The two integral conventions agree even for a nonintegrable integrand. -/
theorem K_eq (α : ℝ) (f : Field) : Local.K α f = Kernel.convolve (plane α) f := by
  funext x
  rw [Local.K_integral, Kernel.convolve_eq, pointKernel_eq]

local instance pointVolume : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

theorem K_even_zero (α : ℝ) {f : Field} (he : ∀ z, f (-z) = f z) : Local.K α f 0 = 0 := by
  have h := integral_neg_eq_self (fun z : Point => f z • plane α (0-z)) volume
  simp only [he, zero_sub, neg_neg, plane_odd, smul_neg, integral_neg] at h
  rw [K_eq, Kernel.convolve_eq]
  simp only [zero_sub, plane_odd, smul_neg, integral_neg, neg_eq h, neg_zero]

end Gsqg.Plane.Recovery
