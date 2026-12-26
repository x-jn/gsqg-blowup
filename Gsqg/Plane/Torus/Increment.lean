module

public import Gsqg.Plane.Torus.IncrementKernel
public import Gsqg.Plane.Torus.IncrementDiff
public import Gsqg.Plane.Torus.IncrementFourier

/-!
# The periodic velocity as a whole-plane increment

We evaluate one absolutely convergent space-time integral in two ways.
The difference of heat derivatives is taken before applying Fubini. No
periodic copy is discarded and the scalar may have a nonzero mean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ContDiff

namespace Gsqg.Plane.Torus
open HeatBound Synthesis

variable {α : ℝ} {f : Field} {v : Point}

/-- The Mellin integral gives the actual angular multiplier, with its
zero mode killed by differentiation. -/
theorem component_series (ha : 0 < α) (hu : α < 1) (hf : SmoothPeriodic f)
    (hv : UnitDirection v) (c x : Point) {d : Mode → ℝ}
    (hd : ∀ k, d k = Constant.angle k v) :
    Integrable (component α f c x v) ∧
    (∫ z, component α f c x v z) =
      realSeries (coeff α f d) (c+x) - realSeries (coeff α f d) c := by
  obtain ⟨hi,he⟩ := integral_component ha hf hv c x (heatD_increment_integrable ha hu hv x)
  obtain ⟨h₁,e₁⟩ := heatD_integral_series ha hu hv hf (c+x) hd
  obtain ⟨h₂,e₂⟩ := heatD_integral_series ha hu hv hf c hd
  refine ⟨hi,?_⟩
  rw [he, integral_sub h₁ h₂, mul_sub, e₁, e₂]

/-- At any center the increment of the lift of the torus velocity is
the centered planar velocity of the entire translated periodic scalar. -/
theorem velocity_inc (ha : 0 < α) (hu : α < 1) {f : Field} {u : Point → Point}
    (hf : SmoothPeriodic f) (hs : ContDiff ℝ ∞ u) (hp : Periodic u)
    (hl : VelocityLaw α f u) (c : Point) :
    Exterior.inc α (fun y : E => f (c + Local.L.symm y)) = fun x => u (c+x) - u c := by
  have h2 : α ≤ 2 := by linarith
  have he : u = Synthesis.velocity α f :=
    FourierUnique.velocity_unique hs.continuous (Synthesis.velocity_smooth h2 hf).continuous hp
      (Synthesis.velocity_periodic _ _) hl (Synthesis.velocity_law h2 hf)
  funext x
  obtain ⟨h₁,e₁⟩ := component_series ha hu hf (v := (0,-1)) (by simp [UnitDirection]) c x
    (d := west) (fun k => by simp [west, Constant.angle_apply])
  obtain ⟨h₂,e₂⟩ := component_series ha hu hf (v := (1,0)) (by simp [UnitDirection]) c x
    (d := north) (fun k => by simp [north, Constant.angle_apply])
  rw [inc_product, integral_pair h₁ h₂, e₁, e₂, he]
  rfl

end Gsqg.Plane.Torus
