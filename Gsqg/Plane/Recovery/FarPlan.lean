module

public import Gsqg.Plane.Recovery.FarMotion
public import Gsqg.Plane.Recovery.Kernel
public import Gsqg.Plane.Core.MotionZoom

@[expose] public section

/-!
# The three smooth terms and the scaled rough source

This file identifies the translated reference velocity directly in terms
of the fields supplied to the strip solver. No symmetry of the transported
scalar or of the wave is used.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.Plane.Recovery.Far.Displaced

open MovingFrame
open HeatAnalytic (plane)
open VelocityPhysical (cutoff)

variable {α C d S t w : ℝ} {ρ : ℝ → ℝ} {q p W : Field} {s : Set Point}
  {M : ℝ → Mat}

def linearDrift (F : Frame S M) (t : ℝ) : Mat :=
  ((2 * chi (M t) (F.e t)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    shear (M t) (F.e t) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

theorem linearDrift_apply (F : Frame S M) (t : ℝ) (z : Point) :
    linearDrift F t z = F.drift t z := rfl

/-- The rotation and dilation take both poles of the relative velocity
to the corresponding poles in strip coordinates. -/
theorem relativeK_frame (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S) (q : Field)
    (b : ℝ) (z : Point) :
    F.B w t (b • Core.relativeK α q (F.A w t z)) =
      (b * (F.δ w t)^(-α)) • Core.relativeK α (q ∘ F.A w t) z := by
  have h := K_frame (α := α) F hw ht q 0
  rw [map_zero] at h
  rw [Core.relativeK,Core.relativeK,map_smul,map_sub,K_frame F hw ht,h,← smul_sub,smul_smul]


/-- Removing the true-center value commutes with the splitting of the
self field. The derivative of this equality is used after the plateau. -/
theorem relativeK_self (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d)
    (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S) (q : Field)
    (hq : Measurable (q ∘ F.A w t)) (hk : HasCompactSupport (q ∘ F.A w t))
    (hu : ∀ y, (q ∘ F.A w t) y ∈ Icc (0:ℝ) 1) (b : ℝ) (a z : Point) :
    F.B w t (b • Core.relativeK α q (F.A w t z)) =
      shifted (field α ρ d (b * (F.δ w t)^(-α)) (q ∘ F.A w t)) a (z+a) +
      (b * (F.δ w t)^(-α)) • (Kernel.convolve (cutoff α ρ d) (q ∘ F.A w t) z -
        Kernel.convolve (cutoff α ρ d) (q ∘ F.A w t) 0) := by
  rw [relativeK_frame F hw ht, Core.relativeK, K_eq,
    Far.split hα h1 hc hd hq hk hu z, Far.split hα h1 hc hd hq hk hu 0,
    shifted,field, Pi.smul_apply,Pi.smul_apply,add_sub_cancel_right]
  simp only [smul_add,smul_sub]
  abel


theorem reference_eq (ν ε : ℝ) (F : Frame S M) (t : ℝ) (U : Point → Point)
    (a : Point) (s : Set Point) (q p W : Field) (Z : Point) :
    reference α ρ d ν ε (linearDrift F t) U a s q p W Z =
      F.drift t Z +
        (U (Z-a) + shifted (field α ρ d ν q) a Z +
          shifted (field α ρ d (ν*ε) (outside s a p)) a Z +
          (ν*ε) • Kernel.convolve (plane α) (s.indicator (fun y => p (y-a))) Z +
          ν • Kernel.convolve (cutoff α ρ d) W Z) := by
  rw [reference,linearDrift_apply]
  abel

end Gsqg.Plane.Recovery.Far.Displaced
