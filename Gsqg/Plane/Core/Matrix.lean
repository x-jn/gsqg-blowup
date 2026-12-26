module

public import Gsqg.Plane.Core.Matrix.Clock
public import Gsqg.GeneralMatrixOuter

/-!
# The ordinary strip matrix in physical time

The two thresholds are uniform in the trial data and in the selected
frequencies. The matrix path below is the derivative of the velocity
of the same scalar supplied to the comparison argument.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.Matrix

open Set Filter
open StripTimes (q nextScale)
open FirstScale (duration)
open StripMatrixLate (path)

variable {P : Weighted.Front} {α d l T S c₀ cA CA cA' CA' f τ H : ℝ}
  {ν g g' : ℝ → ℝ} {W : Path} {K : ℕ → ℝ}

/-- The single lower cutoff on the initial scale suffices at every
ordinary index. The frequency can still vary with the index. -/
theorem threshold (hc₀ : 0 < c₀) (ht : 0 < τ) (hi : ℝ) (K : ℕ → ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, K 500 ≤ Scales.Q b (n+1) ∧
      ∀ f : ℝ, 0 < f → f ≤ hi →
        2 * τ * (Scales.L b (n+1))^40 ≤ duration c₀ f (Scales.L b (n+1)) :=
  Scales.all_strips (GeneralMatrix.outer_threshold hc₀ ht hi K)

/-- The full S4 theorem supplies every matrix hypothesis required
before the physical residual is tested. -/
theorem of_result (h : GeneralMatrix.Result P α d l T S f cA CA K ν W)
    (hCA : 0 ≤ CA) (hc : K 500 ≤ q l) (hS : 2*τ*nextScale l^40 ≤ S) :
    Strip T (q l) (nextScale l) S (GeneralMatrix.shear P α) cA CA f τ ν (path α d W) :=
  ⟨h.continuous,h.trace,h.outer hCA hc hS⟩

/-- Use the physical frame and the constants common to the seed and
ordinary strips without changing the chosen scalar or its matrix. -/
theorem of_result_frame (h : GeneralMatrix.Result P α d l T S f cA CA K
      (TimeChange.speed α H T g) W)
    (hCA : 0 ≤ CA) (hc : K 500 ≤ q l) (hS : 2*τ*nextScale l^40 ≤ S)
    (hl : EqOn g g' (Icc 0 T)) (hc' : cA' ≤ cA) (hC' : CA ≤ CA') :
    Strip T (q l) (nextScale l) S (GeneralMatrix.shear P α) cA' CA' f τ
      (TimeChange.speed α H T g') (path α d W) :=
  ((of_result h hCA hc hS).congr (speed_congr α H hl)).weaken hc' hC'

end Gsqg.Plane.Core.Matrix
