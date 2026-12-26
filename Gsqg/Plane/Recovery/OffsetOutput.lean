module

public import Gsqg.ComparisonData

/-! # The assigned velocity and the translated initial slice -/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Gsqg.Plane.Recovery.Offset
open MovingFrame
variable {S w R : ℝ} {M : ℝ → Mat} {F : Frame S M} {U : Velocity} {W : Path}

/-- Inputs from S1, S2 and S3, before subtracting the physical field.
The external part of the vertical integral is charged separately. -/
structure Output {M : ℝ → Mat} (F : Frame S M) (R w E Q Cw γ : ℝ)
    (a : ℝ → Point) (q₀ : Field) (W : Path) (U : Velocity) where
  cont : ContinuousOn W.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  range : ∀ r ∈ Icc 0 S, ∀ x, W r x ∈ Icc (0:ℝ) 1
  plateau : ∀ r ∈ Icc 0 S, ∀ x : Point, |x.2| ≤ 3/4 → W r x = 1
  support : ∀ r ∈ Icc 0 S, ∀ x : Point, 5/4 ≤ |x.2| → W r x = 0
  approx : ∀ y : Point, |y.1| ≤ R / 2 * w → |q₀ y - W 0 (w⁻¹ • y + a 0)| ≤ exp (-2*E)
  diff : ∀ r ∈ Ioo 0 S, ∀ y, DifferentiableAt ℝ W.uncurry (r,y)
  transport : ∀ r ∈ Ioo 0 S, ∀ y : Point, |y.1| ≤ R/2 →
    |fderiv ℝ W.uncurry (r,y) (1,F.drift r y + U r y)| ≤ exp (-2*E)
  gradient : ∀ r ∈ Ioo 0 S, ∀ y : Point, ‖fderiv ℝ (W r) y‖ ≤ Q ^ Cw
  self : ℝ → ℝ
  ext : ℝ
  self_nonneg : ∀ r ∈ Icc 0 S, 0 ≤ self r
  ext_nonneg : 0 ≤ ext
  self_int : IntervalIntegrable self volume 0 S
  self_budget : (∫ r in (0:ℝ)..S, self r) ≤ γ/8
  ext_budget : S * ext ≤ γ/8
  vertical : ∀ r ∈ Icc 0 S, ∀ y : Point, |y.1| ≤ R/2 → |y.2| ≤ 1/2 →
    |(U r y).2| ≤ self r + ext

theorem Output.budget {Cw γ E Q : ℝ} {a : ℝ → Point} {q₀ : Field}
    (s : Output F R w E Q Cw γ a q₀ W U) :
    (∫ r in (0:ℝ)..S, s.self r + s.ext) ≤ γ/4 := by
  rw [intervalIntegral.integral_add s.self_int intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  linarith only [s.self_budget,s.ext_budget]

end Gsqg.Plane.Recovery.Offset
