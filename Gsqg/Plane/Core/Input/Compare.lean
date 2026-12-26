module

public import Gsqg.Plane.Core.Input.Recovery
public import Gsqg.Plane.Core.Input.Solver
public import Gsqg.Plane.Recovery.CompareCore

/-!
# Inputs for the physical packet comparison

Given the two exact matching equations, the scalar comparison uses
the chosen strip and the given planar flow with the same width.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.InputReads

open MovingFrame
open StripSpace (Parameters)
open Recovery (V₀)
open Scales (L H Q)

set_option maxRecDepth 14000
set_option maxHeartbeats 800000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ} {x : a.enlarge.space}
  {F : Frame p.T (d.M n x)} {b : ℝ → ℝ} {u : GeneralInputs.Datum (p.params a n)}
  {V₀' V₁ : Velocity} {W : Path} {q₀ : Field} {m : ℕ} {B : ℕ → ℝ}
  {K K₁ A Z : ℝ}

def inputs
    (h : InputReads u (d.M n x) b F (fun t => V₀ d x F t) (fun t => Recovery.source d x F t))
    (hr : p.Ready a)
    (hm : LaterStretch.Member p.c p.C p.τ (L p.b n) (H p.b n) (Scales.p p.b n) F b)
    (ha : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g p.T))
    (hq : packet a x n = q₀)
    (hK : 0 ≤ K) (hb : ComparisonScales.Bounds a.α a.c p.γ K p.Cw p.C A p.b n)
    (hc : TrajectoryBox.Control F (d.family.v x) (a.width n) (Q p.b (n+1)) (H p.b (n+1)) Z
      (TrajectoryBox.outerRadius p.b n) a.α)
    (hK₁ : ComparisonField.PlaneBound a.α K₁)
    (hext : p.T * ComparisonField.allowance a.α a.c p.CV K₁ p.b n ≤ p.γ/8)
    (hresult : GeneralEarly.Result u.frame a.α (p.Cw+6) (L p.b n) (H p.b n)
      p.γ (a.width n) (fun r => StripProjection.coord (u.p r) []) u.θ V₀' V₁ W q₀ m B) :
    Recovery.ComparisonData.Inputs d x n F A K q₀ W (stripVelocity u W) := by
  have hw : a.width n = Widths.w (L p.b n) := by
    rw [StripSpace.Parameters.width,hr.scale]
    rfl
  have hq' : ∀ z ∈ cell, StripSpace.Parameters.profile x.val (n+1) z = q₀ z :=
    fun z hz => (hr.box.packet_cell x n z hz).symm.trans (congrFun hq z)
  rw [hw] at hc
  exact ⟨hr,hK,hb,Recovery.ComparisonData.fixed_of_match hr hq' ha,hm.grow.2,Z,hc,
    h.plan_output (x := x) hr (d.family.flow x) hm hK₁ hext
      ((by norm_num : (2:ℝ) ≤ 128).trans hb.large) hresult⟩

end Gsqg.Plane.Core.InputReads
