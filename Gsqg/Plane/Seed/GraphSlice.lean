module

public import Gsqg.FirstGraphResult

/-!
# The horizontal period of the isolated first wave

There is no periodization in the transverse coordinate. The scalar is
defined by the same labels as in the graph equation. Its horizontal
period is 2π divided by the chosen frequency.
-/

@[expose] public section
noncomputable section
open Set
open scoped Gsqg.GraphFront

namespace Gsqg.Plane.Seed.Reference

open WaveResolvent (Space)
open WaveCoefficients (Coeff)
open FirstWaveInitial (profile)
open LevelComparison (domain scalar rescale)
open LevelVelocity (slice)
open LevelGraph (W)

theorem periodic_slice {F : Weighted.Front} {l r t : ℝ}
    {A : Coeff (Space F 1)} {Z : LevelGraph.Point → ℝ}
    (hp : 0 < l)
    (hZ : ∀ x : ℝ, ∀ y : VerticalJet.domain F.ε,
      Z ((t,x),y) = (WavePhysical.wave A r x y).re) :
    let u := slice (W (Weighted.p F) (fun _ => l) Z) t
    ∀ X Y, u (X+2*Real.pi/l,Y) = u (X,Y) := by
  let w := profile A r l
  have hw : EqOn w (rescale Z t l) (domain F.ε) := by
    rintro ⟨x,y⟩ hxy
    have hy : y ∈ VerticalJet.domain F.ε := (LevelVelocity.domain_eq _).ge hxy.2
    exact (FirstWaveInitial.profile_mem _ _ _ _ _ hy).trans (hZ _ ⟨y,hy⟩).symm
  have heq : scalar (Weighted.p F) w = slice (W (Weighted.p F) (fun _ => l) Z) t :=
    (FirstGraphResult.scalar_congr hw).trans (LevelComparison.scalar_eq _ _ _ (fun _ => l))
  have hper : ∀ X Y, w (X+2*Real.pi/l,Y) = w (X,Y) := by
    simpa only [Nat.cast_one,div_one] using
      FirstWaveInitial.periodic A r hp (show 0 < (1:ℕ) by decide)
  dsimp only
  rw [← heq]
  exact FirstGraphResult.periodic hper _

end Gsqg.Plane.Seed.Reference
