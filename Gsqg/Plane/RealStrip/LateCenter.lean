module

public import Gsqg.Plane.RealStrip.LateCenterEstimate
public import Gsqg.Plane.RealStrip.GeneralWindowsResult

@[expose] public section

/-! # Late centre velocity of the selected real strip -/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateCenter

open Set Filter
open Weighted (Front)
open LevelVelocity (slice Kd)
open Gsqg.ComparisonGeneral (scalar)
open GeneralInputs (Params)
open RealStrip.GeneralWaves (graph params)
open RealStrip.GeneralWindowsProposition (Result)
open StripTimes (epsilon q)
open GevreyBump (ρ)

set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {α : ℝ}

/-- The fixed point comparison gives the exact exponent in the centre
estimate, with no multiplicative constant remaining. -/
theorem late_center_budget (F : Front) (hα : 0 < α) (ha : α < 1) (K B : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params} {he : F.ε ≤ 1/10}
      {lo f U D V N R Z C' : ℝ} {m : ℕ}
      (h : Result s F he lo f U D V N R Z C' n₆ n₇ m), s.α = α → s.l = l →
      ∀ i : Datum s, let i₀ := ofSymmetric (i.base h.b.valid)
      let z₀ : Correction.Space F (params h.A.scale.prepared h.w i) := h.z i₀
      ∀ u : LateSpace.Space F (params h.A.scale.prepared h.w i), Correction.embed u = h.z i₀ →
      ‖h.z i - z₀‖ ≤ K * q s.l ^ B * epsilon s.l ^ (3/2:ℝ) →
      ∀ t ∈ Icc (h.b.joining i) s.T,
        ‖Kd ρ s.α s.d (slice (scalar F i.frame f (graph h.w h.Y h.z i)) t) 0‖ ≤
          epsilon s.l ^ (5/4:ℝ) := by
  filter_upwards [estimate F hα ha K B n₆ n₇] with l hl
  intro s he lo f U D V N R Z C' m h ea el i
  exact hl h.A.scale.prepared h.w h.Y h.z ea el h.solution.admissible i
    (h.y.graph_base i h.b.valid) (fun t x _ hy => h.y.graph_bound i t x hy)

end Gsqg.Plane.RealStrip.LateCenter
