module

public import Gsqg.Plane.Local

/-!
# Separation of the transported core and exterior

The two passive components use the same physical velocity. The exterior
is constant on an open neighborhood of the transported core.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Gsqg.Plane.Local

/-- Separation in physical Euclidean coordinates on a closed slab. -/
def Separated (S : ℝ) (F G : Data) (r δ B : ℝ) (x₀ : E) (u : VectorPath) : Prop :=
  ∀ p : SmoothField S (pullVelocity u), ∀ t ∈ Icc 0 S, ∀ x : E,
    (r < ‖x - p.forwardE t x₀‖ → F (p.backwardE t x) = 0) ∧
    (‖x - p.forwardE t x₀‖ < r + δ → G (p.backwardE t x) = G x₀) ∧
    ‖fderiv ℝ (fun y => G (p.backwardE t y)) x‖ ≤ B

end Gsqg.Plane.Local
