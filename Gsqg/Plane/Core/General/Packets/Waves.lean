module

public import Gsqg.Plane.Core.General.Packets
public import Gsqg.Plane.Core.General.Packets.Geometry
public import Gsqg.Plane.Core.Packets.Waves
public import Gsqg.Plane.Core.General.History

/-!
# Physical prefixes, from the first wave to the current strip

In the normalized spatial coordinates the fixed first wave has height
`σ ^ (-α)`. All later heights and profiles are the actual trial data.
We split the velocity of a transported prefix into the velocities of
these same waves, each transported by the common inverse flow.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped ContDiff

namespace Gsqg.Plane.Core

namespace General

/-- The first term and all later terms with their physical indexing. -/
theorem prefixField_sum {p : Plan} {a : StripSpace.Parameters} (q : Field) (σ : ℝ)
    (x : Space p a) (n : ℕ) (z : Point) :
    General.prefixField q σ x n z =
      ∑ i ∈ Finset.range (n+1), General.height σ x i * General.wave q σ x i z := by
  rw [Finset.sum_range_succ', add_comm]
  rfl

end General

namespace Plan.Ready

open General (Space)

variable {T t : ℝ} {u Φ Ψ : Velocity}
variable {p : Plan} {a : StripSpace.Parameters} {q : Field} {R σ : ℝ} (h : p.Ready a)
include h

/-- Separate the older waves, the present packet and the younger
normalized scalar at any trial, before matching a profile. -/
theorem normalizedTrial_waves (q : Field) (σ : ℝ) (x : Space p a) (n : ℕ) (z : Point) :
    General.normalizedTrial q σ x z =
      (∑ i ∈ Finset.range (n+1), General.height σ x i * General.wave q σ x i z) +
      General.amplitude x n * General.packet x n z +
      General.mass x (n+1) * General.normalized x n z := by
  rw [← General.prefixField_sum,h.mass_normalized,General.normalizedTrial,Pi.add_apply,
    h.rest_block x n z,h.rest_split x n z,General.prefixField]
  simp only [add_assoc]

theorem height_pos (hσ : 0 < σ) (x : Space p a) (i : ℕ) : 0 < General.height σ x i := by
  cases i with
  | zero => exact Real.rpow_pos_of_pos hσ _
  | succ n => exact h.amplitude_pos x n

theorem rest_le_height (hσ : 0 < σ) (hσ' : σ ≤ 1) (x : Space p a) (i : ℕ) (z : Point) :
    General.rest x i z ≤ General.height σ x i := by
  cases i with
  | zero =>
    exact (h.rest_le_one x 0 z).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ hσ' (neg_nonpos.mpr h.box.αpos.le))
  | succ n => exact (h.rest_mass x (n+1) z).2.trans (h.mass_le x n)

theorem wave_smooth (hq : Seed R q) (σ : ℝ) (x : Space p a) (i : ℕ) :
    ContDiff ℝ ∞ (General.wave q σ x i) := by
  cases i with
  | zero => exact hq.smooth.comp (contDiff_id.const_smul σ)
  | succ n => exact h.packet_smooth x n

theorem wave_range (hq : Seed R q) (σ : ℝ) (x : Space p a) (i : ℕ) (z : Point) :
    General.wave q σ x i z ∈ Icc (0:ℝ) 1 := by
  cases i with
  | zero => exact hq.range _
  | succ n => exact h.packet_range x n z

theorem wave_zero (hq : Seed R q) (σ : ℝ) (x : Space p a) (i : ℕ) :
    General.wave q σ x i 0 = 1 := by
  cases i with
  | zero => simp only [General.wave,smul_zero,hq.plateau.self_of_nhds]
  | succ n => exact h.packet_zero x n

theorem wave_compact (hq : Seed R q) (hσ : 0 < σ) (x : Space p a) (i : ℕ) :
    HasCompactSupport (General.wave q σ x i) := by
  cases i with
  | zero =>
    have hc : HasCompactSupport q :=
      HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz =>
        hq.support z (le_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h)))
    exact hc.comp_smul hσ.ne'
  | succ n => exact h.packet_compact x n

theorem wave_continuous (hq : Seed R q) (σ : ℝ) (i : ℕ) :
    Continuous fun y : Space p a × Point => General.wave q σ y.1 i y.2 := by
  cases i with
  | zero => exact hq.smooth.continuous.comp (continuous_snd.const_smul σ)
  | succ n => exact h.packet_continuous n

theorem wave_input (hq : Seed R q) (hσ : 0 < σ) (x : Space p a) (i : ℕ)
    (hf : Motion T u Φ Ψ) (ht : t ∈ Icc 0 T) :
    Local.BddInput (General.wave q σ x i ∘ Ψ t) :=
  hf.component_input ht (h.wave_smooth hq σ x i).continuous (h.wave_compact hq hσ x i)

theorem prefixField_velocity (hq : Seed R q) (hσ : 0 < σ) (x : Space p a) (n : ℕ)
    (hf : Motion T u Φ Ψ) (ht : t ∈ Icc 0 T) :
    Local.K a.α (General.prefixField q σ x n ∘ Ψ t) =
      ∑ i ∈ Finset.range (n+1), General.height σ x i • Local.K a.α (General.wave q σ x i ∘ Ψ t) := by
  let f : ℕ → Field := fun i => General.height σ x i • (General.wave q σ x i ∘ Ψ t)
  have hsum : General.prefixField q σ x n ∘ Ψ t = ∑ i ∈ Finset.range (n+1), f i := by
    funext z
    rw [Function.comp_apply,General.prefixField_sum,Finset.sum_apply]
    rfl
  have hi (i : ℕ) : Local.BddInput (f i) := (h.wave_input hq hσ x i hf ht).smul _
  rw [hsum,(K_finset h.box.αpos h.box.αlt hi _).2]
  exact Finset.sum_congr rfl fun i _ => Local.K_smul h.box.αpos h.box.αlt (h.wave_input hq hσ x i hf ht) _

/-- The same finite expansion holds after subtracting the velocity
of the reference particle at the material origin. -/
theorem prefixField_relative_velocity (hq : Seed R q) (hσ : 0 < σ) (x : Space p a) (n : ℕ)
    (hf : Motion T u Φ Ψ) (ht : t ∈ Icc 0 T) :
    relativeK a.α (General.prefixField q σ x n ∘ Ψ t) =
      ∑ i ∈ Finset.range (n+1), General.height σ x i • relativeK a.α (General.wave q σ x i ∘ Ψ t) := by
  funext z
  rw [relativeK,h.prefixField_velocity hq hσ x n hf ht,Finset.sum_apply,Finset.sum_apply,
    Finset.sum_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,relativeK,smul_sub]

end Plan.Ready

end Gsqg.Plane.Core
