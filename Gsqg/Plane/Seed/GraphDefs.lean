module

public import Gsqg.FirstMatrix

/-!
# Differentiated graph equation for the isolated first wave

Taking the limit of horizontal derivatives allows the additive
renormalization of the potential to drop out.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology Gsqg.GraphFront
namespace Gsqg.Plane.Seed

open LevelVelocity (Gd)
open GevreyBump (ρ)
open FirstStretch (full)

def Tends (F : Weighted.Front) (α L f : ℝ) (Z : LevelGraph.Point → ℝ) : Prop :=
  ∀ t ∈ full L, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
    ∃ dZ : ℝ, HasDerivWithinAt (fun s => Z ((s,x),y)) dZ (full L) t ∧
      Tendsto (fun d => f * deriv (LevelGraph.bracket (Gd ρ α d) (Weighted.p F)
        (fun _ => f) Z 1 0 0 t y) x) atTop (𝓝 dZ)

def ReferenceGraph (α : ℝ) (ha : 0 < α) (hu : α < 1) (ε : ℝ) : Prop :=
  ∃ F : Weighted.Front, F.ε ≤ 1/10 ∧ F.ε ≤ ε ∧
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ L : ℝ in atTop,
      ∃ (f u R G : ℝ) (z : Weighted.H F × Weighted.H F)
        (g : WaveCone.Frozen F ha hu f u R G z) (Z : LevelGraph.Point → ℝ),
        f ∈ Icc lo hi ∧ WeightedBlock.m F (Dispersion.input ha hu le_rfl f) < 0 ∧
        FirstMatrix.Graph F (WaveAssembly.seed g 0) L f Z ∧
        ContDiff ℝ ∞ (FirstMatrix.scalar F f Z 0) ∧ Tends F α L f Z

end Gsqg.Plane.Seed
