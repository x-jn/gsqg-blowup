module

public import Gsqg.Plane.Core.General.Space
public import Gsqg.Kernel

/-!
# Physical radii of the recovered strips

The first strip is kept at its full normalized scale. Every other
strip is the compact central copy of the corresponding profile.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Gsqg.Plane.Core.General

open MovingFrame

variable {p : Plan} {a : StripSpace.Parameters}

def wave (q : Field) (σ : ℝ) (x : Space p a) : ℕ → Field
  | 0 => fun z => q (σ • z)
  | n+1 => packet x n

def height (σ : ℝ) (x : Space p a) : ℕ → ℝ
  | 0 => σ ^ (-a.α)
  | n+1 => amplitude x n

structure Plateaux (q : Field) (σ : ℝ) (x : Space p a) (Ψ : Velocity)
    (n : ℕ) (r : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ i ≤ n, ∀ t ∈ p.I, 0 < r i t
  ordered : ∀ i ≤ n, ∀ t ∈ p.I, r n t ≤ r i t
  cost : ∀ i ≤ n, ∀ t ∈ p.I,
    height σ x i * (r i t) ^ (-a.α) ≤ 2 * p.γ ^ (-a.α) * Scales.H p.b i
  plateau : ∀ i ≤ n, ∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤ 2 * r i t →
    wave q σ x i (Ψ t z) = 1

/-- The scale separation is recorded against both the previous
plateau and the unit disk of the normalized exterior field. -/
structure Separated (q : Field) (σ : ℝ) (x : Space p a) (Ψ : Velocity)
    (n : ℕ) (r : ℕ → ℝ → ℝ) {M : ℝ → Mat} (F : Frame p.T M) : Prop
    extends Plateaux q σ x Ψ n r where
  gap : ∀ t ∈ p.I,
    F.δ (a.width n) t / min 1 (r n t) ≤ exp (-(9/10) * √(Scales.L p.b n))

end Gsqg.Plane.Core.General
