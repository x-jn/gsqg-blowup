module

public import Gsqg.Plane.Core.Input.Velocity
public import Gsqg.Plane.Recovery.Field

/-!
# Physical clock and field read by the chosen ordinary strip

Both characteristics in the untruncated younger source and in the
current packet are the actual inverse planar motion.
-/

@[expose] public section
noncomputable section

open Set Metric

namespace Gsqg.Plane.Core.InputReads

open MovingFrame
open StripSpace (Parameters)
open StripSource (region)
open Recovery (late V₀ phat)

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ} {x : a.enlarge.space}
  {F : Frame p.T (d.M n x)} {b : ℝ → ℝ} {u : GeneralInputs.Datum (p.params a n)}

theorem matched_speed
    (h : InputReads u (d.M n x) b F (fun t => V₀ d x F t) (fun t => Recovery.source d x F t))
    (hr : p.Ready a) (ha : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g p.T))
    (t : p.I) :
    TimeChange.speed a.α (Scales.H p.b (n+1)) p.T u.frame.g t = Recovery.speed d x F t := by
  have hh := amplitude_speed (x := x) (F := F) ha t
  rw [show a.L 0 = p.b by rw [hr.scale,Scales.L_zero]] at hh
  exact (h.speed a.α (Scales.H p.b (n+1)) t.property).trans hh.symm

theorem plan_assigned
    (h : InputReads u (d.M n x) b F (fun t => V₀ d x F t) (fun t => Recovery.source d x F t))
    (hr : p.Ready a) (ha : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g p.T))
    (W : Path) (t : p.I) (z : Point) (hz : ‖z‖ ≤ (p.params a n).R / 2) :
    stripVelocity u W t z = V₀ d x F t z +
      late d x F t • Kernel.convolve (HeatAnalytic.plane a.α)
        ((region p.γ (p.params a n).R).indicator (phat d x F t)) z +
      Recovery.speed d x F t • Kernel.convolve
        (VelocityPhysical.cutoff a.α GevreyBump.ρ (p.params a n).d) (W t) z := by
  have hb : z ∈ Compactness.box (p.params a n).R :=
    mem_closedBall_zero_iff.mpr (hz.trans (by linarith only [(p.params a n).R_pos]))
  have hθ := h.normalized_convolution (s := p.params a n) (a := a) (n := n) (x := x) (Ψ := d.family.Ψ x)
    hr.box t (HeatAnalytic.plane a.α) z
  have hc : Kernel.convolve (HeatAnalytic.plane a.α) (u.θ t) z =
      late d x F t • Kernel.convolve (HeatAnalytic.plane a.α)
        ((region p.γ (p.params a n).R).indicator (phat d x F t)) z := by
    rw [Recovery.late_eq d x F t hr.box]
    exact hθ
  exact (stripVelocity_at u W t z).trans
    (congrArg₂ (fun a b : Point => a + b)
      (congrArg₂ (fun a b : Point => a + b) (h.field t hb) hc)
      (congrArg (fun r : ℝ => r • Kernel.convolve (VelocityPhysical.cutoff a.α GevreyBump.ρ
        (p.params a n).d) (W t) z) (h.matched_speed hr ha t)))

end Gsqg.Plane.Core.InputReads
