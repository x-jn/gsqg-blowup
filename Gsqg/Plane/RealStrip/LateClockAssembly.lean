module

public import Gsqg.Plane.RealStrip.LateClock
public import Gsqg.Plane.RealStrip.ComparisonProfiles

@[expose] public section

/-! # The real late graph assembled from the four physical traces -/

noncomputable section
open Set
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.Plane.RealStrip.LateClock

open Weighted (Front)
open Mixed (mixed)
open LevelGraph (bands)
open TimeChange (clock)
open LateSpace (Params J)
open Correction (Space)
open VerticalJet (domain)
open Gsqg.Plane.RealStrip.LateTime (dGraph)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {F : Front} {p : Params} {τ T α : ℝ} {ν phys lam B : ℝ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {z : Space F p} {N : ℝ → ℝ → J F}
    {Z V : LevelGraph.Point → ℝ} {K : ℝ}

/-- Once the differentiated potential identity is established for the
full sum, no further regularity or admissibility hypotheses are needed. -/
theorem Piece.late (g : Piece F τ T phys Z V K) (hK : K ≤ 1/32)
    {d : ℝ} {β : ℝ → ℝ} {Ψ : ℝ → Gsqg.Point → ℝ}
    (he : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
      V ((t,x),y) = phys t * deriv (LevelGraph.bracket (LevelVelocity.Gd GevreyBump.ρ α d)
        (Weighted.p F) phys Z (ν t) (β t) (Ψ t) t y) x) :
    ComparisonProfiles.Late F T τ α d phys ν β Ψ Z := by
  obtain ⟨u,hm,hu,hv⟩ := g.spectrum
  exact ⟨g.smooth,⟨mixed,u,hm,
    fun t ht => (hu _ ht).trans (ENNReal.ofReal_le_ofReal hK),
    fun t ht x y hy => by rw [hv t ht x y hy,Complex.ofReal_re]⟩,
    fun t ht x y hy => (g.derivative t ht x y hy).congr_deriv (he t ht x y hy)⟩

section Assembly

/-- The four terms of the physical trace. The remaining identity is
purely spatial, between a Fourier integral and a horizontal derivative
of the physical bracket. The equality includes the entire inverse
clock factor in the correction. -/
theorem assemble {Y L H U V W : LevelGraph.Point → ℝ}
    (hY : Piece F τ T phys Y U (1/128))
    (hL : Piece F τ T phys L V (1/128))
    (hH : Piece F τ T phys H W (1/128))
    (hZ : Piece F τ T phys (curve z T ν) (velocity ha h1 lam B z N T ν) (1/128))
    {d : ℝ} {β : ℝ → ℝ} {Ψ : ℝ → Gsqg.Point → ℝ}
    (he : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
      U ((t,x),y) + V ((t,x),y) + W ((t,x),y) +
        ν t * SlowProfile.get (domain F.ε) 1 0 y
          (dGraph ha h1 lam B z N (clock T ν t) x) =
        phys t * deriv (LevelGraph.bracket (LevelVelocity.Gd GevreyBump.ρ α d)
          (Weighted.p F) phys (Y+L+H+curve z T ν) (ν t) (β t) (Ψ t) t y) x) :
    ComparisonProfiles.Late F T τ α d phys ν β Ψ (Y+L+H+curve z T ν) :=
  (((hY.add hL).add hH).add hZ).late (by norm_num) he

end Assembly

end Gsqg.Plane.RealStrip.LateClock
