module

public import Gsqg.Plane.Local.Basic
public import Gsqg.LevelVelocity

/-!
# Velocity estimates used in the horizontal truncation

The weight is taken in the product norm. The scale of a finite kernel
may be selected after prescribing the tolerance in either comparison.
-/

@[expose] public section
noncomputable section

open Set Filter
namespace Gsqg.Plane.Seed

open LevelVelocity (Kd)
open GevreyBump (ρ)

structure Layer (B : ℝ) (q : Field) : Prop where
  continuous : Continuous q
  range : ∀ z, q z ∈ Icc (0 : ℝ) 1
  support : ∀ z : Point, B ≤ |z.2| → q z = 0
  even : ∀ z, q (-z) = q z

def Close (δ : ℝ) (q W : Field) : Prop :=
  ∀ z, |q z - W z| ≤ δ * (1 + ‖z‖)

structure KernelControl (α C : ℝ) : Prop where
  positive : 0 < C
  slab : ∀ {B : ℝ} {q : Field}, 1 ≤ B → Layer B q →
    ∀ x, ‖Local.K α q x‖ ≤ C * B
  weighted : ∀ {B δ : ℝ} {q W : Field}, 1 ≤ B → 0 ≤ δ →
    Layer B q → Layer B W → Close δ q W →
    ∀ x, ‖Local.K α q x - Local.K α W x‖ ≤ C * B * δ * (1 + ‖x‖)
  truncate : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℝ in atTop, ∀ {W : Field}, Layer 2 W →
    ∀ x, ‖Kd ρ α d W x - Local.K α W x‖ ≤ ε
  gradient : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℝ in atTop,
    ∀ {B δ : ℝ} {q W : Field}, 1 ≤ B → 0 ≤ δ →
    Layer B q → Layer B W → Close δ q W → HasCompactSupport q →
    (∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1) → (∀ z : Point, |z.2| ≤ 17/20 → W z = 1) →
    ‖fderiv ℝ (Local.K α q) 0 - fderiv ℝ (Kd ρ α d W) 0‖ ≤ C * B * δ + ε

end Gsqg.Plane.Seed
