module

public import Gsqg.Plane.Recovery.FarRelative
public import Gsqg.Plane.Recovery.OldGeneralControl
public import Gsqg.Plane.Core.General.Input.Recovery

/-! # The exact error along the moving, translated path

The two reference velocities are read on the same square. The subtracted
correction is evaluated at the true center, whose translated coordinate
is the offset itself.
-/

@[expose] public section
noncomputable section
open Set Metric
namespace Gsqg.Plane.Recovery.Offset

open MovingFrame
open Core.General (Space Scene packet normalized amplitude mass shift stripVelocity InputReads)
open StripSpace (Parameters)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {p : Core.Plan} {a : Parameters} {n : ℕ} {d : Scene p a} {A : Set (Space p a)}
  (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A)
  {u : RealStrip.Datum (p.params a n)}
  (reads : InputReads u (d.M n x.val) (s.reference x) (s.frame x)
    (fun t => V₀ d x.val (s.frame x) t) (fun t => source d x.val (s.frame x) t))
  {W : Path}
  (o : Output (s.frame x) (p.params a n).R (a.width n) (p.params a n).M
    (Scales.Q p.b (n+1)) p.Cw p.γ (s.shift x) (packet x.val n) W (stripVelocity u W))

include hr ham reads

theorem assigned_reference (W : Path) (t : p.I) (Z : Point)
    (hz : Z ∈ Compactness.box (p.params a n).R) :
    reference d x.val (s.frame x) t (W t) Z =
      (s.frame x).drift t Z + stripVelocity u W t Z := by
  rw [reference,reads.plan_assigned hr (ham x) W t Z hz]

include o

theorem formula (t : p.I) (z : Point)
    (hz : z + s.shift x t ∈ Compactness.box (p.params a n).R) :
    (s.frame x).residual (a.width n) (d.family.v x.val) t z =
      (stripVelocity u W t (z + s.shift x t) - stripVelocity u W t (s.shift x t)) +
      (correction d x.val (s.frame x) t (W t) z - correction d x.val (s.frame x) t (W t) 0) := by
  have hw : Continuous (W t) := continuousOn_univ.mp (o.cont.uncurry_left t.val t.property)
  have ha : shift x.val n t ∈ Compactness.box (p.params a n).R := by
    have h : ‖shift x.val n t‖ ≤ (p.params a n).R := old_shift_fits hr x.val n t
    exact mem_closedBall_zero_iff.mpr (h.trans (by linarith only [(p.params a n).R_pos]))
  have hh := centered_formula hr d x.val (s.frame x) t (W t) hw.measurable
    (o.range _ t.property) z
  have hd : (s.frame x).drift t (z + shift x.val n t) =
      (s.frame x).drift t z + (s.frame x).drift t (shift x.val n t) :=
    map_add (Far.Displaced.linearDrift (s.frame x) t) z _
  rw [assigned_reference hr s ham x reads W t (z + shift x.val n t) hz,
    assigned_reference hr s ham x reads W t (shift x.val n t) ha,hd] at hh
  apply add_left_cancel (a := (s.frame x).drift t z)
  rw [hh,Core.General.Scene.Stage.shift]
  abel

/-- The form for the transported comparison uses the inner half-box. -/
theorem formula_inner (r : ℝ) (hr' : r ∈ p.I) (z : Point)
    (hz : ‖z + s.shift x r‖ ≤ (p.params a n).R / 2) :
    (s.frame x).residual (a.width n) (d.family.v x.val) r z =
      (stripVelocity u W r (z + s.shift x r) - stripVelocity u W r (s.shift x r)) +
      (correction d x.val (s.frame x) r (W r) z - correction d x.val (s.frame x) r (W r) 0) :=
  formula hr s ham x reads o ⟨r,hr'⟩ z
    (mem_closedBall_zero_iff.mpr (hz.trans (by linarith only [(p.params a n).R_pos])))

end Gsqg.Plane.Recovery.Offset
