module

public import Gsqg.Plane.RealStrip.ExteriorFields
public import Gsqg.Plane.RealStrip.EarlyGraph
public import Gsqg.Plane.RealStrip.EarlyData

@[expose] public section

/-!
# Early band bounds and continuous dependence of the exterior velocities
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralExterior

open Set Filter MeasureTheory Real
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.ComparisonExterior (smooth_bound roughCost band rough_bound)
open scoped Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {τ : ℝ} {s : Params}

namespace Fields

theorem input (h : Fields s) :
    EarlyData.Data s.M s.γ s.c₁ s.L (coarse s) (src s) :=
  ⟨h.valid.alpha,h.valid.upper,h.radius,h.cutoff,h.size,h.scale,h.valid.hV,h.order,h.valid.hg',
    (coarse s).continuous,(src s).continuous,fun z => z.1.rough z.2⟩

theorem analytic (h : Fields s) (x : Datum s) (ht : τ ≤ s.T) (m : ℕ) :
    EarlyGraph.BandField m (Gsqg.EarlyGraph.coarse s.α s.l (2^(m+1))
      (ExteriorPotential.exponent s.CM)) (Gsqg.ComparisonGeneral.restrict τ (V₀ x)) := by
  have hK : 0 ≤ factor s :=
    mul_nonneg (rpow_nonneg s.Q_pos.le _) (rpow_nonneg s.D_pos.le _)
  rw [funext (V₀_restrict x ht)]
  constructor
  · exact (EarlyData.smooth_continuous h.radius h.cutoff h.size h.scale h.valid.hV h.order
      (x.p.continuous.comp (parameter ht)) continuous_snd).continuousOn
  · intro t
    rw [Gsqg.EarlyGraph.coarse,mul_assoc]
    exact smooth_bound (h.smooth (x.p (Gsqg.EarlyStability.incl ht t))) hK (m+1)

theorem rough (h : Fields s) (x : Datum s) (ht : τ ≤ s.T) (m : ℕ) :
    EarlyGraph.BandField m (Gsqg.EarlyGraph.rough s.α s.l (roughCost s.α m) s.c₁)
      (Gsqg.ComparisonGeneral.restrict τ (V₁ x)) := by
  rw [funext (V₁_restrict x ht)]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact Gsqg.EarlyData.rough_continuous h.valid.alpha h.valid.upper h.valid.hg' s.R_pos.le
      ((x.θ.continuous.comp (parameter ht)).comp continuous_subtypeVal)
      (fun _ => x.rough _) continuous_subtypeVal.snd (fun p => band p.property)
  · intro t
    exact rough_bound h.valid.alpha h.valid.upper h.valid.hg' s.R_pos.le
      (x.rough (Gsqg.EarlyStability.incl ht t)) (m+1)

theorem convergence (h : Fields s) {u : ℕ → Datum s} {x : Datum s} (hu : Tendsto u atTop (𝓝 x))
    (r : ℝ) :
    TendstoUniformly
      (fun n (p : s.I × Gsqg.EarlyStability.Ball r) =>
        EarlyData.exterior s.M (coarse s) (src s) (u n,p.1) p.2)
      (fun p : s.I × Gsqg.EarlyStability.Ball r =>
        EarlyData.exterior s.M (coarse s) (src s) (x,p.1) p.2) atTop :=
  h.input.uniform hu r

/-- The velocity used throughout the early iteration is also the cutoff
of the true rough velocity, even for points in the rough slab. -/
theorem cut_eq (h : Fields s) (x : Datum s) (t : s.I) (z : Point) :
    EarlyData.exterior s.M (coarse s) (src s) (x,t) z =
      Gsqg.EarlyGraph.cutoff z • (V₀ x t z +
        Kernel.convolve (HeatAnalytic.plane s.α) (x.θ t) z) := by
  rw [V₀_at,smul_add,← RoughPhysical.cut_eq (x.rough t) h.valid.hg' h.valid.alpha h.valid.upper]
  rfl

theorem physical_limit (h : Fields s) {u : ℕ → Datum s} {x : Datum s}
    (hu : Tendsto u atTop (𝓝 x)) (r : ℝ) :
    let v := fun (y : Datum s) (p : s.I × Gsqg.EarlyStability.Ball r) =>
      Gsqg.EarlyGraph.cutoff p.2 • (V₀ y p.1 p.2 +
        Kernel.convolve (HeatAnalytic.plane s.α) (y.θ p.1) p.2)
    TendstoUniformly (fun n => v (u n)) (v x) atTop := by
  have hh := h.convergence hu r
  simp only [h.cut_eq] at hh
  exact hh

end Fields

end Gsqg.Plane.RealStrip.GeneralExterior
