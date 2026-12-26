module

public import Gsqg.Plane.Exterior.Regularity
public import Gsqg.Plane.Exterior.Parameters
public import Gsqg.Plane.Exterior.GeneralInterface
public import Gsqg.Plane.PeriodicReplica

/-!
# Local insertion into a periodic background

The scalar is periodic in the physical coordinates. Its centered velocity
in rescaled coordinates uses the absolutely convergent kernel difference
on the whole plane. In particular all images of the core contribute to
that velocity, whereas the planar obstruction sees only the central copy.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Real ENNReal ContDiff

namespace Gsqg.Plane.Torus

open Local Exterior

def Symmetry (e : Bool) (f : Field) : Prop := e = true → ∀ x, f (-x) = f x

/-- Support and low modes belong to the same perturbation. The square of
the Sobolev norm uses ordinary area in the physical periodic cell. -/
def Statement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Field, SmoothPeriodic f → Symmetry e f →
    ∀ s : ℝ, s < 1 + α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r → ∀ F : Finset Mode,
      ∃ b : Field, SmoothPeriodic b ∧ Symmetry e b ∧
        (∀ x ∈ cell, r ≤ ‖x‖ → b x = 0) ∧
        (∀ k ∈ F, Gsqg.fourier b k = 0) ∧
        Summable (Replica.energy s b) ∧ (2 * π)^2 * (∑' k, Replica.energy s b k) < ε^2 ∧
        0 < Gsqg.lifetime α (f+b) ∧ Gsqg.lifetime α (f+b) < ENNReal.ofReal τ

def period (δ : ℝ) (k : Mode) : Point := δ⁻¹ • lattice k

def Repeats (δ : ℝ) (g : E → ℝ) : Prop :=
  ∀ y k, g (y + L (period δ k)) = g y

def carry (g : E → ℝ) (Ψ : Velocity) (t : ℝ) (y : E) : ℝ :=
  g (L (Ψ t (L.symm y)))

def increment (α : ℝ) (g : E → ℝ) (Ψ : Velocity) (t : ℝ) : Point → Point :=
  inc α (carry g Ψ t)

def outside (α : ℝ) (f : Data) (p g j : E → ℝ) (Ψ : Velocity) : Velocity :=
  fun t => increment α (p - (f : E → ℝ)) Ψ t + (increment α g Ψ t + increment α j Ψ t)

structure Component (δ R m l : ℝ) (g : E → ℝ) : Prop where
  mpos : 0 < m
  lpos : 0 < l
  periodic : Repeats δ g
  plateau : ∀ y, ‖y‖ ≤ 5 * R → g y = 0
  bound : ∀ y, ‖g y‖ ≤ m
  lip : ∀ x y, ‖g x - g y‖ ≤ l * ‖x-y‖

structure Initial (α δ R ε : ℝ) (f : Data) (p g j : E → ℝ) (m l n k : ℝ) : Prop where
  core : ∀ y, ‖f y‖ ≤ 2
  support : ∀ y, f y ≠ 0 → ‖y‖ ≤ R / 8
  copy : ∀ y, ‖y‖ ≤ 5 * R → p y = f y
  continuous : Continuous p
  bound : ∀ y, ‖p y‖ ≤ 2
  copies : ∀ y, p y ≠ 0 → ∃ i : Mode, ‖L.symm y - period δ i‖ ≤ R/8
  first : Component δ R m l g
  second : Component δ R n k j
  small₁ : m^(1-α)*l^α ≤ ε
  small₂ : n^(1-α)*k^α ≤ ε

structure Evolution (α δ T : ℝ) (p g j : E → ℝ) (v Φ Ψ : Velocity) : Prop where
  flow : Core.Motion T v Φ Ψ
  fixed : ∀ t ∈ Icc 0 T, Φ t 0 = 0
  backward_mp : ∀ t ∈ Icc 0 T, MeasurePreserving (Ψ t)
  free : DivergenceFree T v
  periodic : ∀ t ∈ Icc 0 T, ∀ z i, v t (z + period δ i) = v t z
  lipschitz : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x y, ‖v t x - v t y‖ ≤ M * ‖x-y‖
  split : ∀ t ∈ Icc 0 T, v t = increment α p Ψ t + (increment α g Ψ t + increment α j Ψ t)

structure Control (α R ε D T η B : ℝ) : Prop extends Tolerance α R ε D T (η/2) B where
  image : (4 : ℝ)^(1-α)*(4/R)^α ≤ loss α * ε
  far : (2 * farCoefficient α + 16 * incrementConstant α) * R^(-α) ≤ η/2

def BoundSlope (g : E → ℝ) (Ψ : Velocity) (t l : ℝ) : Prop :=
  ∀ x y, ‖carry g Ψ t x - carry g Ψ t y‖ ≤ l * ‖x-y‖

structure Bounds (R D T l k : ℝ) (g j : E → ℝ) (v Ψ : Velocity) : Prop where
  drift : ∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ D * (R + ‖x‖)
  first : ∀ t ∈ Icc 0 T, BoundSlope g Ψ t (16*l)
  second : ∀ t ∈ Icc 0 T, BoundSlope j Ψ t (16*k)

end Gsqg.Plane.Torus
