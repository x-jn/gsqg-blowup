module

public import Gsqg.Plane.Recovery.Field
public import Gsqg.Plane.Recovery.Kernel
public import Gsqg.Plane.Recovery.FarSplit
public import Gsqg.Plane.Recovery.SpreadMotion

/-!
# The current packet in the scaled physical frame

Rotation and dilation apply to the exact whole-plane law. The current
packet has compact support in the moving frame. This gives absolute
convergence for both terms of the kernel splitting.
-/

@[expose] public section
noncomputable section

open Set Real
namespace Gsqg.Plane.Recovery

open MovingFrame
open StripSpace (Parameters)

variable {p : Core.Plan} {a : Parameters} {n : ℕ}

theorem self_split (h : Core.Box a) (d : Core.Scene p a) (x : a.enlarge.space)
    (F : Frame p.T (d.M n x)) (t : p.I) (z : Point) :
    F.B (a.width n) t (a.amplitude x.val (n+1) •
      Local.K a.α (Core.packet a x n ∘ d.family.Ψ x t) (F.A (a.width n) t z)) =
      selfField d x F t z + speed d x F t • Kernel.convolve
        (VelocityPhysical.cutoff a.α GevreyBump.ρ (p.params a n).d) (fhat d x F t) z := by
  have hw : 0 < a.width n := exp_pos _
  have hf : Continuous (fhat d x F t) ∧ HasCompactSupport (fhat d x F t) :=
    SpreadMotion.transported (motion d x) hw (h.packet_smooth x n).continuous
      (h.packet_compact x n) F t
  have hu (y : Point) : fhat d x F t y ∈ Icc (0 : ℝ) 1 := h.packet_range x n _
  rw [map_smul,K_frame F hw t.property,smul_smul,K_eq]
  change speed d x F t • Kernel.convolve (HeatAnalytic.plane a.α) (fhat d x F t) z = _
  rw [Far.split h.αpos h.αlt GevreyBump.cutoff (p.params a n).d_pos
    hf.1.measurable hf.2 hu z,smul_add]
  rfl

end Gsqg.Plane.Recovery
