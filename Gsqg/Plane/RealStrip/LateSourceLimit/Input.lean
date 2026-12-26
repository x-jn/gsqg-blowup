module

public import Gsqg.LateSourceLimit
public import Gsqg.Plane.RealStrip.LateSpectralLimit.Space
public import Gsqg.Plane.RealStrip.LateRadiusLimit

@[expose] public section

/-!
# Real corrections in the common mixed spectrum

The slow profile, waves, exterior paths and mixed operations are the
original ones. The real correction embeds into the same unweighted
space with the same distance formula and analytic bound.
-/
noncomputable section
namespace Gsqg.Plane.RealStrip.LateSourceLimit
open MeasureTheory Set Filter Topology
open scoped Gsqg.GraphFront
open Weighted (Front)
open LateSpace (Params)
open Correction (Space)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc moved includePath)
open Gsqg.LateRadiusLimit (Analytic)
open Gsqg.LateSynthesis (radiusOK)
open LateContraction (ball)

export Gsqg.LateSourceLimit (Background InputQ Row Wave graph frozenGraph linear quadratic shear
  exterior residue Converges AnalyticAt SmallAt linear_limit shear_limit backward_small
  exterior_limit quadratic_limit residue_limit comp_limit join_cont join_limit)
namespace AnalyticAt
export Gsqg.LateSourceLimit.AnalyticAt (graph)
end AnalyticAt

set_option maxRecDepth 12000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {p : Params} {ρ : ℝ}

def input (u : Space F p) : InputQ p.Q F :=
  (LateSynthesis.integrable u).toL1 (LateSynthesis.U u)

theorem input_analytic (u : Disc F p) (hr : radiusOK p ρ) :
    Analytic ρ (LateSpace.bot p * ball p.Q) (input u.val) := by
  have h := LateRadiusLimit.correction u.val hr
  exact ⟨h.exponential,h.bound.trans (mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp u.property) (LateSpace.bot_pos p).le)⟩

theorem input_dist {a b : p.I} (u : Space F (moved p a)) (v : Space F (moved p b)) :
    dist (input (p := moved p a) u) (input (p := moved p b) v) = dist (includePath u) (includePath v) := by
  rw [L1.dist_eq_integral_dist,LateSpectralLimit.distance,← LateSynthesis.distance_eq]
  apply integral_congr_ae
  filter_upwards [(LateSynthesis.integrable u).coeFn_toL1,
    (LateSynthesis.integrable v).coeFn_toL1] with k hu hv
  rw [dist_eq_norm,input,input,hu,hv]
  rfl

theorem input_limit {a : ℕ → p.I} {b : p.I} (un : ∀ i, Space F (moved p (a i)))
    (u : Space F (moved p b))
    (hu : Tendsto (fun i => includePath (un i)) atTop (𝓝 (includePath u))) :
    Tendsto (fun i => input (p := moved p (a i)) (un i)) atTop (𝓝 (input u)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  have he (i : ℕ) := input_dist (p := p) (a := a i) (b := b) (un i) u
  simpa only [he] using hu

end Gsqg.Plane.RealStrip.LateSourceLimit
