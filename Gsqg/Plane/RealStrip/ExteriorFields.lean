module

public import Gsqg.GeneralExterior
public import Gsqg.Plane.RealStrip.ComparisonExterior

@[expose] public section

/-!
# Exterior velocities of an independent ordinary strip

Construct the velocity and potential on the active bands from the
closed-box jets in (H3) and the L¹ class in (H4). The projected smooth
field is global. The physical identification of the rough field is used
only away from its support. For early times only its product with the
fixed spatial cutoff needs global continuity.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralExterior

open Set Filter MeasureTheory Real
open GeneralInputs (Params Valid)
open ExteriorGaussian (Source)
open Gsqg.Plane.RealStrip.ExteriorPotential (projectedReal velocity)
open Gsqg.Plane.RealStrip.ComparisonExterior (rotated rotated_eq)
open EarlyKernel (Domain)
open scoped ContDiff Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {α CV CM τ : ℝ} {s : Params}

def coarse (s : Params) : C(Datum s × s.I, Smooth s) :=
  ⟨fun z => z.1.p z.2,RealStrip.continuous_p s⟩

def src (s : Params) : C(Datum s × s.I, Source) :=
  ⟨fun z => z.1.θ z.2,RealStrip.continuous_θ s⟩

export Gsqg.GeneralExterior (factor parameter constants)

/-- One threshold suffices for all projections, all orders and the
spectral cutoff of the physical family. -/
structure Fields (s : Params) : Prop where
  valid : Valid s
  radius : 2 ≤ s.R
  scale : 0 < s.D
  order : 1 ≤ s.M
  cutoff : 0 < s.d
  size : s.d ≤ s.R
  cut : 2 * ExteriorSmooth.bandwidth (ExteriorPotential.constant s.CV) s.M s.D ≤ 1
  smooth : ∀ p : Smooth s, ExteriorPotential.Bounds p s.M (factor s)
  error : ∀ p : Smooth s, ∀ z : Point, |z.1| ≤ s.R → |z.2| ≤ 3/2 →
      ‖RealStrip.coord p [] z - velocity p s.M z‖ ≤ exp (-3*s.M)

/-- Index zero of the scalar projection estimates has arbitrary real base
scale. The degree exponent is independent of all outer cutoffs. -/
theorem uniform (ha : 0 < α) (h₁ : α < 1) (hv : 1 ≤ CV) (hm : 1 ≤ CM) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, s.α = α → s.CV = CV → s.CM = CM → s.l = l →
      Valid s → Fields s := by
  filter_upwards [ExteriorPotential.scale_choices ha h₁ hm CV,ExteriorPotential.part_a ha h₁ hm hv,
    ExteriorPotential.part_b.{0} ha h₁ hm hv le_rfl] with l hnum hp hb
  intro s hα hcv hcm hl hs
  subst α CV CM l
  obtain ⟨hR,_,hM,hd,_,_,hw⟩ := hnum 0
  have h₀ : 1 ≤ s.M := le_trans (by norm_num : (1:ℝ) ≤ 10) hM
  refine ⟨hs,hR,s.D_pos,h₀,s.d_pos,hd,hw,(hb 0).1,?_⟩
  · exact fun p z hx hy => (Kernel.norm_le_radius _).trans ((hp 0 p).2 z.1 z.2 hx hy)

def V₀ (x : Datum s) : Velocity :=
  EarlyTransport.read (S := s.T) (fun p => velocity (x.p p.1) s.M p.2)

def V₁ (x : Datum s) : Velocity :=
  EarlyTransport.read (S := s.T) (fun p => Gsqg.EarlyData.rough s.α (x.θ p.1) p.2)

def potential (x : Datum s) : Path :=
  EarlyTransport.read (S := s.T) (fun p =>
    projectedReal (x.p p.1) s.M p.2 + ExteriorJets.potential s.α (x.θ p.1) p.2)

theorem V₀_at (x : Datum s) (t : s.I) (z : Point) :
    V₀ x t z = velocity (x.p t) s.M z :=
  EarlyTransport.read_at _ t z

theorem V₁_at (x : Datum s) (t : s.I) (z : Point) :
    V₁ x t z = Gsqg.EarlyData.rough s.α (x.θ t) z :=
  EarlyTransport.read_at _ t z

theorem potential_at (x : Datum s) (t : s.I) :
    potential x t = projectedReal (x.p t) s.M + ExteriorJets.potential s.α (x.θ t) :=
  funext (EarlyTransport.read_at _ t)

theorem V₀_restrict (x : Datum s) (ht : τ ≤ s.T) (p : Domain τ) :
    Gsqg.ComparisonGeneral.restrict τ (V₀ x) p =
      velocity (x.p (Gsqg.EarlyStability.incl ht p.1)) s.M p.2 :=
  V₀_at x (Gsqg.EarlyStability.incl ht p.1) p.2

theorem V₁_restrict (x : Datum s) (ht : τ ≤ s.T) (p : Domain τ) :
    Gsqg.ComparisonGeneral.restrict τ (V₁ x) p =
      Gsqg.EarlyData.rough s.α (x.θ (Gsqg.EarlyStability.incl ht p.1)) p.2 :=
  V₁_at x (Gsqg.EarlyStability.incl ht p.1) p.2

namespace Fields

theorem physical (h : Fields s) (x : Datum s) (t : s.I) (z : Point)
    (hy : |z.2| ∈ Icc (1/2:ℝ) (3/2)) :
    V₁ x t z = Kernel.convolve (HeatAnalytic.plane s.α) (x.θ t) z := by
  rw [V₁_at]
  exact RoughPhysical.rough_eq_closed (x.rough t) h.valid.hg' h.valid.alpha h.valid.upper z hy

theorem approximation (h : Fields s) (x : Datum s) :
    (∀ t : s.I, ∀ z : Point, |z.1| ≤ s.R/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      ‖RealStrip.coord (x.p t) [] z - V₀ x t z‖ ≤ exp (-3*s.M)) ∧
    (∀ t : s.I, ∀ z : Point, |z.1| ≤ s.R/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      V₁ x t z = Kernel.convolve (HeatAnalytic.plane s.α) (x.θ t) z) := by
  constructor
  · intro t z hx hy
    rw [V₀_at]
    exact h.error _ _ (by linarith [h.radius]) (by linarith [hy.2])
  · intro t z _ hy
    exact h.physical x t z ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem velocity_eq (h : Fields s) (x : Datum s) (t : ℝ) (ht : t ∈ s.I)
    (X Y : ℝ) (hy : 3/4 < |Y|) (hy' : |Y| < 5/4) :
    DifferentiableAt ℝ (potential x t) (X,Y) ∧
      (V₀ x + V₁ x) t (X,Y) = MatrixContinuity.rotatedGradient (potential x t) (X,Y) := by
  let r : s.I := ⟨t,ht⟩
  have h₀ := (h.smooth (x.p r)).smooth.differentiable (by simp) (X,Y)
  have h₁ := (RoughPhysical.potential_derivative (x.rough r) h.valid.hg'
    h.valid.alpha h.valid.upper (X,Y)
      ⟨by change 1/2 < |Y|; linarith,by change |Y| < 3/2; linarith⟩).differentiableAt
  rw [show potential x t = _ from potential_at x r]
  refine ⟨h₀.add h₁,?_⟩
  change V₀ x r (X,Y) + V₁ x r (X,Y) = _
  rw [V₀_at,V₁_at]
  change rotated (projectedReal (x.p r) s.M) (X,Y) +
    rotated (ExteriorJets.potential s.α (x.θ r)) (X,Y) = _
  rw [rotated_eq h₀,rotated_eq h₁]
  simp only [MatrixContinuity.rotatedGradient,fderiv_add h₀ h₁,map_add]

end Fields

end Gsqg.Plane.RealStrip.GeneralExterior
