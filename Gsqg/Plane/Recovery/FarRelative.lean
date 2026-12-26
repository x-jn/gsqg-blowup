module

public import Gsqg.Plane.Recovery.FarOffset
public import Gsqg.Plane.Core.General.Zoom

/-! # Exact physical comparison at the displaced center

The absolute velocity law is used only after both scalar inputs have
been shown to be valid convolution inputs. The old field is already
centered. The self term and the moving exterior term are each centered
at the true origin before being inserted in the reference velocity.
-/

@[expose] public section
noncomputable section
open Set
namespace Gsqg.Plane.Recovery.Offset

open MovingFrame
open Core.General (Space Scene packet normalized amplitude mass rest prefixField shift)
open StripSpace (Parameters)
open StripSource (region)
open VelocityPhysical (cutoff)

variable {p : Core.Plan} {a : Parameters} {n : ℕ}

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

theorem residual (hr : p.Ready a) (d : Scene p a) (x : Space p a)
    (F : Frame p.T (d.M n x)) (t : p.I) (z : Point) :
    F.residual (a.width n) (d.family.v x) t z =
      old d x F t z + speed d x F t • Core.relativeK a.α (fhat d x F t) z +
        late d x F t • Core.relativeK a.α (phat d x F t) z := by
  have hq := (d.family.flow x).component_input t.property
    (hr.packet_smooth x n).continuous (hr.packet_compact x n)
  have hp := (d.family.flow x).component_input t.property
    (hr.normalized_smooth x n).continuous (hr.normalized_compact x n)
  have he : rest x n ∘ d.family.Ψ x t =
      amplitude x n • (packet x n ∘ d.family.Ψ x t) +
      mass x (n+1) • (normalized x n ∘ d.family.Ψ x t) := by
    funext y
    simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,hr.mass_normalized]
    exact hr.rest_split x n _
  have hw : 0 < a.width n := Real.exp_pos _

  rw [Frame.residual,hr.law_prefix d.seed d.scale d.family x n t.property,
    he,Core.relativeK_add hr.box.αpos hr.box.αlt (hq.smul _) (hp.smul _),
    Core.relativeK_smul hr.box.αpos hr.box.αlt hq, Core.relativeK_smul hr.box.αpos hr.box.αlt hp]
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [add_sub_right_comm,map_add,map_add,
    Far.Displaced.relativeK_frame F hw t.property,
    Far.Displaced.relativeK_frame F hw t.property,← add_assoc]
  rfl

section
variable (d : Scene p a) (x : Space p a) (F : Frame p.T (d.M n x)) (t : ℝ) (W : Field)

/-- Reference velocity on all of the plane, before restriction to the
square where the assigned strip velocity agrees. -/
def reference (Z : Point) : Point :=
  F.drift t Z + (V₀ d x F t Z +
    late d x F t • Kernel.convolve (HeatAnalytic.plane a.α)
      ((region p.γ (p.params a n).R).indicator (fun y => phat d x F t (y - shift x n t))) Z +
    speed d x F t • Kernel.convolve (cutoff a.α GevreyBump.ρ (p.params a n).d) W Z)

def correction : Point → Point :=
  Far.Displaced.correction (cutoff a.α GevreyBump.ρ (p.params a n).d)
    (speed d x F t) (mass x (n+1) / amplitude x n)
    (shift x n t) (region p.γ (p.params a n).R) (fhat d x F t) (phat d x F t) W

theorem reference_eq (hr : p.Ready a) (Z : Point) :
    Far.Displaced.reference a.α GevreyBump.ρ (p.params a n).d (speed d x F t)
      (mass x (n+1) / amplitude x n) (Far.Displaced.linearDrift F t) (old d x F t)
      (shift x n t) (region p.γ (p.params a n).R) (fhat d x F t) (phat d x F t) W Z =
      reference d x F t W Z := by
  rw [Far.Displaced.reference_eq,← late_eq d x F t hr]
  rfl

end

theorem centered_formula (hr : p.Ready a) (d : Scene p a) (x : Space p a)
    (F : Frame p.T (d.M n x)) (t : p.I) (W : Field) (hw : Measurable W)
    (hb : ∀ z, W z ∈ Icc (0:ℝ) 1) (z : Point) :
    F.drift t z + F.residual (a.width n) (d.family.v x) t z =
      reference d x F t W (z + shift x n t) - reference d x F t W (shift x n t) +
      correction d x F t W z - correction d x F t W 0 := by
  obtain ⟨hq,hk,hu⟩ := fhat_regular hr d x F t
  obtain ⟨hp,hl,hv⟩ := phat_regular hr d x F t
  have h := Far.Displaced.centered_formula hr.box.αpos hr.box.αlt GevreyBump.cutoff
    (p.params a n).d_pos hq.measurable hk hu hp.measurable hl hv hw hb
    (StripSource.region_compact p.γ (p.params a n).R).measurableSet
    (speed d x F t) (mass x (n+1) / amplitude x n) (Far.Displaced.linearDrift F t)
    (old d x F t) (shift x n t) z

  rw [reference_eq d x F t W hr,reference_eq d x F t W hr,old_zero d x F t t.property,
    sub_zero,Far.Displaced.linearDrift_apply] at h
  rw [residual hr d x F t,late_eq d x F t hr,← add_assoc,← add_assoc]
  exact h

end Gsqg.Plane.Recovery.Offset
