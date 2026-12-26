module

public import Gsqg.Plane.Recovery.Field
public import Gsqg.Plane.Recovery.FarIntegral
public import Gsqg.Plane.Recovery.FarSplit
public import Gsqg.Plane.Core.Terminal.Normalization
public import Gsqg.Plane.Core.Stage

@[expose] public section

/-!
# Continuity of the unprojected field on the trial set

The full prefix is compactly supported on a common compact set transported
by the true flow. The same argument in inverse frame coordinates supplies
common supports for the current and later scalar profiles. The exclusion
rectangle then stays fixed as the frame and time vary.
-/

noncomputable section
open Set Metric Real
namespace Gsqg.Plane.Recovery

open MovingFrame
open StripSpace (Parameters)
open Core.Terminal (joint carried carried_continuous uniform_support)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {p : Core.Plan} {a : Parameters} {n : ℕ} {d : Core.Scene p a}
  {A : Set a.enlarge.space}

/-- Continuity of the actual velocity of a finite prefix over the whole
parameter space, before any matching condition on the new amplitude. -/
theorem continuous_prefixFieldVelocity (d : Core.Scene p a) (hr : p.Ready a) (n : ℕ) :
    Continuous (fun z : (a.enlarge.space × p.I) × Point =>
      prefixFieldVelocity d z.1.1 z.1.2 n z.2) := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp hr.box.data.compact
  obtain ⟨K,hK,hsub⟩ := (hr.box.prefix_regular d.seed d.scale).2.1
  obtain ⟨S,hS,hs⟩ := uniform_support d.family (u := fun x => Core.prefixField a d.q d.σ x n)
    hK (fun x => hsub x n)
  have h := Far.continuous_K (f := carried d.q d.σ d.family n) hr.box.αpos hr.box.αlt
    (carried_continuous hr.box d.seed d.scale d.family n) hS (fun z y hy => hs z hy)
  exact h.add (joint d.family.V d.family.continuous_V)

namespace FieldContinuous

variable (hr : p.Ready a) (hj : d.JointM) (s : d.Stage n A)

include hr hj

private theorem matrix_A :
    Continuous fun z : (A × p.I) × Point =>
      (s.frame z.1.1).A (a.width n) z.1.2 z.2 := by
  have h := FrameExistence.frame_continuous hr.time.le (hj.on_set n A) s.frame
  exact ((h.δ (a.width n)).comp continuous_fst).smul
    ((h.O.comp continuous_fst).clm_apply continuous_snd)

private theorem matrix_B :
    Continuous fun z : A × p.I => (s.frame z.1).B (a.width n) z.2 := by
  have h := FrameExistence.frame_continuous hr.time.le (hj.on_set n A) s.frame
  exact ((h.δ (a.width n)).inv₀ fun z =>
    ((s.frame z.1).δ_pos (w := a.width n) (exp_pos _) z.2.property).ne').smul
      (transpose.continuous.comp h.e)

private theorem width_power :
    Continuous fun z : A × p.I => (s.frame z.1).δ (a.width n) z.2 ^ (-a.α) := by
  have h := FrameExistence.frame_continuous hr.time.le (hj.on_set n A) s.frame
  exact (h.δ (a.width n)).rpow_const fun z => Or.inl
    ((s.frame z.1).δ_pos (w := a.width n) (exp_pos _) z.2.property).ne'

theorem old_joint :
    Continuous (fun z : (A × p.I) × Point => old d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  have hA := matrix_A hr hj s
  have h := (continuous_prefixFieldVelocity d hr n).comp
    ((continuous_fst.fst.subtypeVal.prodMk continuous_fst.snd).prodMk hA)
  exact ((matrix_B hr hj s).comp continuous_fst).clm_apply
    (h.sub (((hj.on_set n A).comp continuous_fst).clm_apply hA))

private theorem carried_profile [CompactSpace A] {u : a.enlarge.space → Field}
    (hc : Continuous fun z : a.enlarge.space × Point => u z.1 z.2)
    (hs : ∀ x y, u x y ≠ 0 → ‖y‖ ≤ π/2) :
    let g := fun z : A × p.I =>
      u z.1.val ∘ d.family.Ψ z.1.val z.2 ∘ (s.frame z.1).A (a.width n) z.2
    Continuous (fun z : (A × p.I) × Point => g z.1 z.2) ∧
      ∃ K : Set Point, IsCompact K ∧ ∀ z y, g z y ≠ 0 → y ∈ K := by
  intro g
  have hA := matrix_A hr hj s
  constructor
  · have h := (joint d.family.Ψ d.family.continuous_Ψ).comp
      ((continuous_fst.fst.subtypeVal.prodMk continuous_fst.snd).prodMk hA)
    exact hc.comp (continuous_fst.fst.subtypeVal.prodMk h)
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp hr.box.data.compact
  obtain ⟨S,hS,hsub⟩ := uniform_support d.family (u := u) (isCompact_closedBall 0 (π/2))
    (fun x y hy => mem_closedBall_zero_iff.mpr (hs x y hy))
  have hB := ((matrix_B hr hj s).comp (continuous_fst (Y := Point))).clm_apply continuous_snd
  refine ⟨_,(isCompact_univ.prod hS).image hB,?_⟩
  intro z y hy
  refine ⟨(z,(s.frame z.1).A (a.width n) z.2 y),⟨mem_univ _,hsub (z.1.val,z.2) hy⟩,?_⟩
  exact (s.frame z.1).B_A (w := a.width n) (exp_pos _) z.2.property y

theorem self_joint [CompactSpace A] :
    Continuous (fun z : (A × p.I) × Point => selfField d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  obtain ⟨hf,K,hK,hsub⟩ := carried_profile hr hj s (u := fun x => Core.packet a x n)
    (hr.box.packet_continuous n) (fun x y hy => hr.box.packet_size x n y hy)
  have hv : Continuous fun z : A × p.I => speed d z.1.val (s.frame z.1) z.2 :=
    ((a.enlarge.continuous_amplitude (n+1)).comp continuous_fst.subtypeVal).mul
      (width_power hr hj s)
  have h := Far.continuous_field (f := fun z : A × p.I => fhat d z.1.val (s.frame z.1) z.2)
    GevreyBump.cutoff (p.params a n).d_pos a.α hv hf hK hsub MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  exact h

theorem late_joint [CompactSpace A] :
    Continuous (fun z : (A × p.I) × Point => outerField d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  obtain ⟨hf,K,hK,hsub⟩ := carried_profile hr hj s (u := fun x => Core.normalized a x n)
    (hr.box.normalized_continuous n) (fun x y hy =>
      hr.box.rest_support x (n+1) y ((hr.box.normalized_ne x n y).mp hy))
  have hv : Continuous fun z : A × p.I => late d z.1.val (s.frame z.1) z.2 :=
    ((hr.box.mass_continuous (n+1)).comp continuous_fst.subtypeVal).mul (width_power hr hj s)
  exact Far.continuous_field (f := fun z : A × p.I => phat d z.1.val (s.frame z.1) z.2)
    GevreyBump.cutoff (p.params a n).d_pos a.α hv hf hK hsub
    (StripSource.region_compact p.γ (p.params a n).R).measurableSet.compl

end FieldContinuous

theorem continuous_V₀_plane (hr : p.Ready a) (hj : d.JointM) [CompactSpace A] (s : d.Stage n A) :
    Continuous (fun z : (A × p.I) × Point =>
      V₀ d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  simp only [V₀,Pi.add_apply]
  exact ((FieldContinuous.old_joint hr hj s).add (FieldContinuous.self_joint hr hj s)).add
    (FieldContinuous.late_joint hr hj s)

/-- The unprojected velocity is jointly continuous before amplitude or
profile matching. Only values are taken in the parameter topology. -/
theorem continuous_V₀ (hr : p.Ready a) (hj : d.JointM) [CompactSpace A] (s : d.Stage n A) :
    Continuous (fun z : (A × p.I) × Compactness.box (p.params a n).R =>
      V₀ d z.1.1.val (s.frame z.1.1) z.1.2 z.2) :=
  (continuous_V₀_plane hr hj s).comp
    (f := fun z : (A × p.I) × Compactness.box (p.params a n).R => (z.1,z.2.val))
    (continuous_fst.prodMk continuous_snd.subtypeVal)

end Gsqg.Plane.Recovery
