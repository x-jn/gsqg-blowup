module

public import Gsqg.Plane.Seed.MotionDefs
public import Gsqg.Plane.Seed.GraphDefs

/-!
# Uniform matrix estimates before truncating the initial scalar
-/

@[expose] public section
noncomputable section
open Set Filter

namespace Gsqg.Plane.Seed

open LevelVelocity (Kd)
open GevreyBump (ρ)

structure WaveControl (α c A L f : ℝ) (W : Path) : Prop extends Motion α A L W where
  matrix : ∀ᶠ d : ℝ in atTop,
    FirstMatrix.Result c A L f (fun t => fderiv ℝ (Kd ρ α d (W t)) 0)

def HasWave (α : ℝ) : Prop :=
  ∃ c A lo hi : ℝ, 0 < c ∧ c ≤ A ∧ 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ L : ℝ in atTop,
    ∃ f ∈ Icc lo hi, ∃ W : Path, WaveControl α c A L f W

end Gsqg.Plane.Seed
