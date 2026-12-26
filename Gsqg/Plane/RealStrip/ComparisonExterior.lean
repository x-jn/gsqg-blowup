module

public import Gsqg.ComparisonExterior
public import Gsqg.Plane.RealStrip.ExteriorPotential

@[expose] public section

/-!
# Tensor bounds on the two transition bands for real data

The rough field estimates already apply to signed data in the slab. For the
regular field we use the mixed derivatives of the unrestricted projection.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonExterior

open Set
open Gsqg.EarlyGraph (region region_open)
open LevelComparison (Bounded)
open Gsqg.Plane.RealStrip.ExteriorPotential (projectedReal velocity)
open Gsqg.ComparisonExterior (density paired)
open scoped ContDiff

export Gsqg.ComparisonExterior (roughCost roughCost_nonneg band rough_bound rotated rotated_eq)

variable {α D C d R M K : ℝ} {p : Class α D C d R}

theorem smooth_bound (h : ExteriorPotential.Bounds p M K) (hK : 0 ≤ K) (m : ℕ) :
    Bounded region m (2^m*K) (velocity p M) := by
  have hf : (fun z => (velocity p M z).1) = -(Partials.coord 1 (projectedReal p M)) := by
    rw [Partials.coord_one h.smooth]; rfl
  have hg : (fun z => (velocity p M z).2) = Partials.coord 0 (projectedReal p M) := by
    rw [Partials.coord_zero h.smooth]; rfl
  have hx : ContDiffOn ℝ m (fun z => (velocity p M z).1) region := by
    rw [hf]
    exact ((Partials.smooth_coord h.smooth _).neg.of_le (by simp)).contDiffOn
  have hy : ContDiffOn ℝ m (fun z => (velocity p M z).2) region := by
    rw [hg]
    exact ((Partials.smooth_coord h.smooth _).of_le (by simp)).contDiffOn
  have hderiv (i j : ℕ) (x : Point) (h' : x ∈ interior region) :=
    (Kernel.norm_le_radius _).trans (h.derivatives i j x.1 x.2 (band (interior_subset h')).2)
  refine paired (Bounded.of_mixed region_open.uniqueDiffOn density hx hK ?_)
    (Bounded.of_mixed region_open.uniqueDiffOn density hy hK ?_)
  · intro i j _ z hz
    simpa [velocity,Real.norm_eq_abs] using (norm_fst_le _).trans (hderiv i j z hz)
  · intro i j _ z hz
    simpa [velocity,Real.norm_eq_abs] using (norm_snd_le _).trans (hderiv i j z hz)

end Gsqg.Plane.RealStrip.ComparisonExterior
