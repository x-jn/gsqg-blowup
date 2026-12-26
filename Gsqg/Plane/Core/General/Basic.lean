module

public import Gsqg.Plane.Core.MotionZoom

/-! # Planar data in a material frame without reflection symmetry -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core.General

open MovingFrame

structure Peak (g : Data) : Prop where
  compact : Compact g
  nonneg : ∀ x, 0 ≤ g x
  nonzero : g ≠ 0
  strict : ∀ x : E, x ≠ 0 → g x < g 0
  flat : ∀ n : ℕ, 0 < n → iteratedFDeriv ℝ n (g : E → ℝ) 0 = 0

/-- External field bounds in product coordinates. The analytic constant
may absorb the fixed equivalence of the two norms on the plane. -/
structure Background (C η T : ℝ) (V : Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ V.uncurry (Local.Slab T)
  free : ∀ t ∈ Icc 0 T, ∀ z, traceless (fderiv ℝ (V t) z)
  small : ∀ t ∈ Icc 0 T, ∀ z, ‖V t z‖ ≤ η * ‖z‖
  rate : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    ‖fderiv ℝ (V t) 0 - fderiv ℝ (V s) 0‖ ≤ η * |t-s|
  analytic : ∀ t ∈ Icc 0 T, ∀ n : ℕ, 0 < n → ∀ z : Point, ‖z‖ ≤ 2 →
    ‖iteratedFDeriv ℝ n (V t) z‖ ≤ C^(n+1) * n.factorial * η

variable {X : Type} [TopologicalSpace X]

/-- A family of genuine planar flows and external fields. -/
structure Family (α C η T : ℝ) (f : X → Field) where
  v : X → Velocity
  V : X → Velocity
  Φ : X → Velocity
  Ψ : X → Velocity
  flow : ∀ x, Motion T (v x) (Φ x) (Ψ x)
  fixed : ∀ x, ∀ t ∈ Icc 0 T, Φ x t 0 = 0
  background : ∀ x, Background C η T (V x)
  law : ∀ x, ∀ t ∈ Icc 0 T, v x t = relativeK α (f x ∘ Ψ x t) + V x t
  continuous_V : Joint T V
  continuous_Φ : Joint T Φ
  continuous_Ψ : Joint T Ψ
  continuous_DV : Continuous fun p : X × Icc (0 : ℝ) T =>
    fderiv ℝ (V p.1 p.2.val) 0

/-- The core theorem in the moving frame, as used for insertion. -/
structure Bundle (α C : ℝ) where
  T : ℝ
  R : ℝ
  η : ℝ
  positive : 0 < T
  large : 2 < R
  small : η ∈ Ioc (0 : ℝ) 1
  X : Type
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  [metrizable : TopologicalSpace.MetrizableSpace X]
  [nonempty : Nonempty X]
  f : X → Data
  continuous : Continuous f
  peak : ∀ x, Peak (f x)
  support : ∀ x z, 3 * R ≤ ‖z‖ → f x z = 0
  center : ∀ x, f x 0 ∈ Icc (1 : ℝ) 2
  impossible : ¬ Nonempty (Family α C η T (fun x => Local.pull (f x)))

attribute [instance] Bundle.topology Bundle.compact Bundle.metrizable Bundle.nonempty

def Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ C : ℝ, 1 ≤ C → Nonempty (Bundle α C)

end Gsqg.Plane.Core.General
