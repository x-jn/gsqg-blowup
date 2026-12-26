module

public import Gsqg.Plane.Core.General.Stage
public import Gsqg.Plane.Core.Terminal.Plateau
public import Gsqg.FrameExistence

/-!
# Dependence of the translated frames on the trial and time

The offset is evaluated as a continuous path on the closed physical
interval. Compactness of any stage gives a common spatial support after
transport and transformation by the inverse moving frame.
-/

@[expose] public section
noncomputable section
open Set Metric Real

namespace Gsqg.Plane.Recovery.Offset.FieldContinuous
open MovingFrame
open StripSpace (Parameters)
open Core.General (Scene Space)
open Core.Terminal (joint)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {p : Core.Plan} {a : Parameters} {n : ℕ} {d : Scene p a}
    {A : Set (Space p a)} (hr : p.Ready a) (hj : d.JointM) (s : d.Stage n A)

theorem shift_joint :
    Continuous (fun z : A × p.I => s.shift z.1 z.2) := by
  have hι : Continuous (fun x : A => x.val) := continuous_subtypeVal
  have hc : Continuous (fun x : A => (Core.General.offset x.val n).val) :=
    ((continuous_apply n).comp hι).snd.snd.subtypeVal
  exact ((hc.comp continuous_fst).eval continuous_snd).congr
    fun z => (Compactness.rep_of_mem (Core.General.offset z.1.val n).val z.2.property).symm

include hr hj

theorem matrix_A :
    Continuous fun z : (A × p.I) × Point =>
      (s.frame z.1.1).A (a.width n) z.1.2 z.2 := by
  have h := FrameExistence.frame_continuous hr.time.le (hj.on_set n A) s.frame
  exact ((h.δ (a.width n)).comp continuous_fst).smul
    ((h.O.comp continuous_fst).clm_apply continuous_snd)

theorem matrix_B :
    Continuous fun z : A × p.I => (s.frame z.1).B (a.width n) z.2 := by
  have h := FrameExistence.frame_continuous hr.time.le (hj.on_set n A) s.frame
  exact ((h.δ (a.width n)).inv₀ fun z =>
    ((s.frame z.1).δ_pos (w := a.width n) (exp_pos _) z.2.property).ne').smul
      (transpose.continuous.comp h.e)

theorem width_power :
    Continuous fun z : A × p.I => (s.frame z.1).δ (a.width n) z.2 ^ (-a.α) := by
  have h := FrameExistence.frame_continuous hr.time.le (hj.on_set n A) s.frame
  exact (h.δ (a.width n)).rpow_const fun z => Or.inl
    ((s.frame z.1).δ_pos (w := a.width n) (exp_pos _) z.2.property).ne'

/-- Inverse-frame images of transported supports lie in a single compact
set obtained from the forward motion on the original compact box. -/
theorem carried_profile [CompactSpace A] {u : Space p a → Field}
    (hc : Continuous fun z : Space p a × Point => u z.1 z.2)
    (hs : ∀ x y, u x y ≠ 0 → ‖y‖ ≤ π/2) :
    let g := fun z : A × p.I =>
      u z.1.val ∘ d.family.Ψ z.1.val z.2 ∘ (s.frame z.1).A (a.width n) z.2
    Continuous (fun z : (A × p.I) × Point => g z.1 z.2) ∧
      ∃ K : Set Point, IsCompact K ∧ ∀ z y, g z y ≠ 0 → y ∈ K := by
  intro g
  constructor
  · have h := (joint d.family.Ψ d.family.continuous_Ψ).comp
      ((continuous_fst.fst.subtypeVal.prodMk continuous_fst.snd).prodMk (matrix_A hr hj s))
    exact hc.comp (continuous_fst.fst.subtypeVal.prodMk h)
  let f := fun z : (A × p.I) × Point =>
    (s.frame z.1.1).B (a.width n) z.1.2 (d.family.Φ z.1.1.val z.1.2 z.2)
  have hf : Continuous f :=
    ((matrix_B hr hj s).comp continuous_fst).clm_apply
      ((joint d.family.Φ d.family.continuous_Φ).comp
        ((continuous_fst.fst.subtypeVal.prodMk continuous_fst.snd).prodMk continuous_snd))
  refine ⟨_,(isCompact_univ.prod (isCompact_closedBall 0 (π/2))).image hf,?_⟩
  intro z y hy
  let w := (s.frame z.1).A (a.width n) z.2 y
  refine ⟨(z,d.family.Ψ z.1.val z.2 w),⟨mem_univ _,mem_closedBall_zero_iff.mpr
    (hs z.1.val _ hy)⟩,?_⟩
  dsimp only [f]
  rw [(d.family.flow z.1.val).right _ z.2.property]
  exact (s.frame z.1).B_A (w := a.width n) (exp_pos _) z.2.property y

end Gsqg.Plane.Recovery.Offset.FieldContinuous
