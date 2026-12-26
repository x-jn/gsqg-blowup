module

public import Gsqg.Plane.Seed.MotionDefs
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The vertical velocity supremum over the full plane

Every fixed point gives a continuous function of time. The supremum
is lower semicontinuous even though its spatial domain is unbounded.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Seed

open LevelVelocity (Kd Gd)
open FirstStretch (full time)
open GevreyBump (ρ)

variable {α A C L : ℝ} {W : Path}

/-- The scalar is continuous in time, tested along constant paths. -/
theorem Motion.time_continuous (h : Motion α A L W) (z : Point) :
    Continuous (fun t : full L => W t z) := by
  have hc : ContinuousOn (fun t => W t z) (full L) := by
    intro t ht
    obtain ⟨_,hd,_⟩ := h.along t ht (hasDerivWithinAt_const t (full L) z)
    exact hd.continuousWithinAt
  exact continuousOn_iff_continuous_domRestrict.mp hc

/-- The cutoff kernel is integrable on the plane, and the tail of
the velocity tends to zero uniformly on the time interval. -/
theorem Motion.velocity_continuous (h : Motion α A L W)
    (hu : α < 1) (hker : KernelControl α C) (z : Point) :
    Continuous (fun t : full L => Local.K α (W t) z) := by
  let U (d : ℝ) (t : full L) := Kd ρ α d (W t) z
  have hlim : TendstoUniformly U (fun t : full L => Local.K α (W t) z) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [hker.truncate (ε/2) (half_pos he)] with d hd t
    rw [dist_comm,dist_eq_norm]
    exact (hd (h.layer _ t.property) z).trans_lt (half_lt_self he)
  apply hlim.continuous
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  let k := MatrixContinuity.rotatedGradient (Gd ρ α d)
  have hi : Integrable k := LevelVelocity.Kd_integrable GevreyBump.cutoff hu hd
  let F := fun (t : full L) (q : Point) => W t (z-q) • k q
  have hm (t : full L) : AEStronglyMeasurable (F t) volume :=
    ((h.layer _ t.property).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hi.aestronglyMeasurable
  have hb (t : full L) : ∀ᵐ q, ‖F t q‖ ≤ ‖k q‖ := by
    refine .of_forall fun q => ?_
    have hy := (h.layer _ t.property).range (z-q)
    rw [show F t q = _ from rfl,norm_smul,Real.norm_of_nonneg hy.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hy.2
  simp only [U,LevelVelocity.Kd_eq,Kernel.convolve]
  exact continuous_of_dominated hm hb hi.norm
    (.of_forall fun q => (h.time_continuous (z-q)).smul continuous_const)

/-- Vertical speed tested over all points in the physical plane. -/
def verticalRate (α : ℝ) (W : Path) (t : ℝ) :=
  ⨆ z : Point, |(Local.K α (W t) z).2|

theorem Motion.vertical_integral (h : Motion α A L W)
    (hu : α < 1) (hker : KernelControl α C) (hL : 0 < L) :
    IntervalIntegrable (verticalRate α W) volume 0 (time L) ∧
    (∀ t ∈ full L, ∀ z, |(Local.K α (W t) z).2| ≤ verticalRate α W t) ∧
    (∫ t in (0:ℝ)..time L, verticalRate α W t) ≤ (1/16) / 8 := by
  let B := (128 * time L)⁻¹
  have ht : 0 < time L := by unfold time; positivity
  have H (t) (ht : t ∈ full L) :
      BddAbove (range fun z => |(Local.K α (W t) z).2|) :=
    ⟨B,forall_mem_range.mpr (h.vertical t ht)⟩
  have hle (t) (ht : t ∈ full L) : verticalRate α W t ≤ B :=
    ciSup_le (h.vertical t ht)
  have hc : LowerSemicontinuous (fun t : full L => verticalRate α W t) :=
    lowerSemicontinuous_ciSup (f := fun (z : Point) (t : full L) => |(Local.K α (W t) z).2|)
      (fun t => H t t.property) (fun z => (h.velocity_continuous hu hker z).snd.abs.lowerSemicontinuous)
  have hm : AEStronglyMeasurable (verticalRate α W) (volume.restrict (full L)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hc.measurable).aestronglyMeasurable
  have hi : IntervalIntegrable (fun _ => B) volume 0 (time L) := intervalIntegrable_const
  have hr : IntervalIntegrable (verticalRate α W) volume 0 (time L) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le] at hi ⊢
    refine Integrable.mono' hi hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [Real.norm_of_nonneg (show 0 ≤ verticalRate α W t from
      (abs_nonneg _).trans (le_ciSup (H t h) 0))]
    exact hle t h
  refine ⟨hr,fun t h z => le_ciSup (H t h) z,
    (intervalIntegral.integral_mono_on ht.le hr hi hle).trans ?_⟩
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold B
  field_simp
  norm_num

end Gsqg.Plane.Seed
