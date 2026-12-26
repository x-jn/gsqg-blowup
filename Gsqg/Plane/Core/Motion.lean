module

public import Gsqg.Plane.Core.Basic

/-!
# Area-preserving motion without parity assumptions

The kinematic estimates common to a symmetric flow and a flow translated
by a material trajectory require only the fields recorded below.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core

/-- A complete smooth area-preserving motion on the slab. -/
structure Motion (T : ℝ) (v Φ Ψ : Velocity) : Prop where
  positive : 0 < T
  smooth : ContDiffOn ℝ ∞ v.uncurry (Local.Slab T)
  forward : ContDiffOn ℝ ∞ Φ.uncurry (Local.Slab T)
  backward : ContDiffOn ℝ ∞ Ψ.uncurry (Local.Slab T)
  initial : Φ 0 = id
  left : ∀ t ∈ Icc 0 T, Function.LeftInverse (Ψ t) (Φ t)
  right : ∀ t ∈ Icc 0 T, Function.RightInverse (Ψ t) (Φ t)
  preserving : ∀ t ∈ Icc 0 T, MeasurePreserving (Φ t)
  trajectory : ∀ z, Transport.Trajectory T v (fun t => Φ t z)

theorem Flow.toMotion {T : ℝ} {v Φ Ψ : Velocity} (h : Flow T v Φ Ψ) :
    Motion T v Φ Ψ :=
  ⟨h.positive,h.smooth,h.forward,h.backward,h.initial,h.left,h.right,h.preserving,h.trajectory⟩

end Gsqg.Plane.Core
