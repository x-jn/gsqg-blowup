module

public import Gsqg.Plane.Seed.KernelDefs
public import Gsqg.Plane.Core.Seed

/-!
# Scalar wave tested on trajectories
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff

namespace Gsqg.Plane.Seed
open FirstStretch (full time)

structure Motion (α A L : ℝ) (W : Path) : Prop where
  initial : ContDiff ℝ ∞ (W 0)
  layer : ∀ t ∈ full L, Layer 2 (W t)
  plateau : ∀ t ∈ full L, ∀ z : Point, |z.2| ≤ 17/20 → W t z = 1
  vertical : ∀ t ∈ full L, ∀ z, |(Local.K α (W t) z).2| ≤ (128 * time L)⁻¹
  along : ∀ t ∈ full L, ∀ {h : ℝ → Point} {u : Point},
    HasDerivWithinAt h u (full L) t →
    ∃ d : ℝ, HasDerivWithinAt (fun s => W s (h s)) d (full L) t ∧
      |d| ≤ A * ‖u - Local.K α (W t) (h t)‖

end Gsqg.Plane.Seed
