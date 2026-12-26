module

public import Gsqg.Plane.Recovery.FarOffset
public import Gsqg.Plane.Recovery.OldGeneralContinuous

/-! # Joint continuity for the translated strip inputs

Neither amplitude matching nor offset matching is imposed here. Pulling
the exterior density to the translated coordinates keeps the indicator
fixed throughout the continuity argument.
-/

@[expose] public section
noncomputable section
open Set Real
namespace Gsqg.Plane.Recovery.Offset

open MovingFrame
open Core.General (Space Scene packet normalized amplitude mass rest shift)
open StripSpace (Parameters)

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {p : Core.Plan} {a : Parameters} {n : ℕ} {d : Scene p a} {A : Set (Space p a)}

namespace FieldContinuous

variable (hr : p.Ready a) (hj : d.JointM) (s : d.Stage n A)

theorem shift_bound (z : A × p.I) :
    ‖s.shift z.1 z.2‖ ≤ StripTimes.epsilon (Scales.L p.b n) := by
  rw [Core.General.Scene.Stage.shift,shift,Compactness.rep_of_mem _ z.2.property]
  exact (Core.General.offset z.1.val n).property.1 _

include hr hj

theorem speed_joint :
    Continuous fun z : A × p.I => speed d z.1.val (s.frame z.1) z.2 :=
  ((hr.amplitude_continuous n).comp continuous_fst.subtypeVal).mul (width_power hr hj s)

theorem late_joint :
    Continuous fun z : A × p.I => late d z.1.val (s.frame z.1) z.2 :=
  ((hr.mass_continuous (n+1)).comp continuous_fst.subtypeVal).mul (width_power hr hj s)

theorem fhat_joint [CompactSpace A] :
    let f := fun z : A × p.I => fhat d z.1.val (s.frame z.1) z.2
    Continuous f.uncurry ∧ ∃ K : Set Point, IsCompact K ∧ ∀ z y, f z y ≠ 0 → y ∈ K :=
  carried_profile hr hj s (u := fun x => packet x n)
    (hr.packet_continuous n) (fun x y hy => hr.packet_size x n y hy)

theorem phat_joint [CompactSpace A] :
    let f := fun z : A × p.I => phat d z.1.val (s.frame z.1) z.2
    Continuous f.uncurry ∧ ∃ K : Set Point, IsCompact K ∧ ∀ z y, f z y ≠ 0 → y ∈ K :=
  carried_profile hr hj s (u := fun x => normalized x n)
    (hr.normalized_continuous n) (fun x y hy =>
      hr.rest_support x (n+1) y ((hr.normalized_ne x n y).mp hy))

theorem self_joint [CompactSpace A] :
    Continuous (fun z : (A × p.I) × Point =>
      selfField d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  obtain ⟨hf,K,hK,hsub⟩ := fhat_joint hr hj s
  have h := Far.continuous_shifted_field
    (f := fun z : A × p.I => fhat d z.1.val (s.frame z.1) z.2)
    GevreyBump.cutoff (p.params a n).d_pos a.α (shift_joint s) (shift_bound s)
    (speed_joint hr hj s) hf hK hsub MeasurableSet.univ
  simp only [Far.shiftedMask,preimage_univ,indicator_univ] at h
  exact h

theorem outer_joint [CompactSpace A] :
    Continuous (fun z : (A × p.I) × Point =>
      outerField d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  obtain ⟨hf,K,hK,hsub⟩ := phat_joint hr hj s
  exact Far.continuous_shifted_field
    (f := fun z : A × p.I => phat d z.1.val (s.frame z.1) z.2)
    GevreyBump.cutoff (p.params a n).d_pos a.α (shift_joint s) (shift_bound s)
    (late_joint hr hj s) hf hK hsub
    (StripSource.region_compact p.γ (p.params a n).R).measurableSet.compl

end FieldContinuous

theorem continuous_V₀_plane (hr : p.Ready a) (hj : d.JointM) [CompactSpace A] (s : d.Stage n A) :
    Continuous (fun z : (A × p.I) × Point =>
      V₀ d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  simp only [V₀,Pi.add_apply]
  exact ((FieldContinuous.old_shift_joint hr hj s).add (FieldContinuous.self_joint hr hj s)).add
    (FieldContinuous.outer_joint hr hj s)

theorem continuous_V₀ (hr : p.Ready a) (hj : d.JointM) [CompactSpace A] (s : d.Stage n A) :
    Continuous (fun z : (A × p.I) × Compactness.box (p.params a n).R =>
      V₀ d z.1.1.val (s.frame z.1.1) z.1.2 z.2) :=
  (continuous_V₀_plane hr hj s).comp
    (f := fun z : (A × p.I) × Compactness.box (p.params a n).R => (z.1,z.2.val))
    (continuous_fst.prodMk continuous_snd.subtypeVal)


end Gsqg.Plane.Recovery.Offset
