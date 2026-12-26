module

public import Gsqg.Plane.Core.General.Stage
public import Gsqg.Plane.Core.General.Widths

/-!
# First matrix class in the material frame

The first reference matrix is common to all trials. The first frame
belongs to the actual observation of each trial, including its motion.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General.Scene

open MovingFrame
open StripSpace (Parameters)
open FirstStretch (b₀)

set_option maxHeartbeats 700000
set_option maxRecDepth 7000

variable {p : Plan} {a : Parameters} {d : Scene p a}

structure FirstData (d : Scene p a) (A : ℝ → Mat) (f : ℝ) : Prop where
  frequency : f ∈ Icc p.lo p.hi
  data : ∀ x, FirstStretch.Data p.cA p.CA f p.τ p.b A (d.M 0 x - A)
  plateau : ∀ x, ∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤ 2*(p.γ/d.σ) →
    d.q (d.σ • d.family.Ψ x t z) = 1

/-- Initialize all trials, before restricting any coordinate. -/
theorem FirstData.stage {U : ℝ → Mat} {f : ℝ} (h : FirstData d U f)
    (hr : p.Ready a) (hc : d.JointM) : Nonempty (d.Stage 0 univ) := by
  have first (x : Space p a) := Matrix.first hr.first h.frequency (h.data x)
  let F := fun x : (univ : Set (Space p a)) => (first x.val).1.some
  have hm (x : (univ : Set (Space p a))) := (first x.val).2 (F x)
  have hu : Continuous fun z : ↥(univ : Set (Space p a)) × p.I => U z.2.val := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hU : Continuous fun t : p.I => U t.val :=
      continuousOn_iff_continuous_domRestrict.mp (h.data z.1.val).Bcont
    exact (hU.comp continuous_snd).continuousAt
  refine ⟨⟨F,fun x => b₀ U (F x),hm,
    Matrix.joint_reference (B := fun _ => U) hr.time.le (hc.on_set 0 univ) F hu,?_⟩⟩
  exact fun x => Separated.first hr d.scale d.contraction x.val (hm x) (h.plateau x.val)

end Gsqg.Plane.Core.General.Scene
