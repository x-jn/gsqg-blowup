module

public import Gsqg.Plane.Core.Basic
public import Gsqg.Kernel

/-!
# Physical radii of the recovered strips

The first strip is kept at its full normalized scale. Every other
strip is the compact central copy of the corresponding profile.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Gsqg.Plane.Core

open MovingFrame

variable (a : StripSpace.Parameters)

def wave (q : Field) (σ : ℝ) (x : a.enlarge.space) : ℕ → Field
  | 0 => fun z => q (σ • z)
  | n+1 => packet a x n

def height (σ : ℝ) (x : a.enlarge.space) : ℕ → ℝ
  | 0 => σ ^ (-a.α)
  | n+1 => a.amplitude x.val (n+1)

structure Plateaux (q : Field) (σ γ b : ℝ) (x : a.enlarge.space) (Ψ : Velocity)
    (n : ℕ) (r : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ i ≤ n, ∀ t ∈ Icc 0 (b^40), 0 < r i t
  ordered : ∀ i ≤ n, ∀ t ∈ Icc 0 (b^40), r n t ≤ r i t
  cost : ∀ i ≤ n, ∀ t ∈ Icc 0 (b^40),
    height a σ x i * (r i t) ^ (-a.α) ≤ 2 * γ ^ (-a.α) * Scales.H b i
  plateau : ∀ i ≤ n, ∀ t ∈ Icc 0 (b^40), ∀ z : Point, Kernel.radius z ≤ 2 * r i t →
    wave a q σ x i (Ψ t z) = 1

/-- The scale separation is recorded against both the previous
plateau and the unit disk of the normalized exterior field. -/
structure Separated (q : Field) (σ γ b : ℝ) (x : a.enlarge.space) (Ψ : Velocity)
    (n : ℕ) (r : ℕ → ℝ → ℝ) {M : ℝ → Mat} (F : Frame (b^40) M) : Prop
    extends Plateaux a q σ γ b x Ψ n r where
  gap : ∀ t ∈ Icc 0 (b^40),
    F.δ (a.width n) t / min 1 (r n t) ≤ exp (-(9/10) * √(Scales.L b n))

end Gsqg.Plane.Core
