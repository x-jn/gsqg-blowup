module

public import Gsqg.Kernel
public import Gsqg.Quotient

@[expose] public section

/-!
# Velocity estimates in the periodic cell

Lemmas 6.2(c,d), assuming the periodic kernel identification and local
bounds from 6.2(a). Coordinates and normalization are those of `Gsqg.Spec`.
We dominate the integral by the sum over the nine neighboring translates,
so singularities across a seam are included in the estimates.
-/

noncomputable section
open MeasureTheory Set Metric
open Real (pi)
open scoped Real

namespace Gsqg.TorusKernel

open Gsqg.Kernel

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α C B : ℝ} {k : Point → Point} {f : Field}

theorem cell_eq : cell = closedBall (0 : Point) π := by
  ext z
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    max_le_iff, abs_le, abs_le]
  change ((-π ≤ z.1 ∧ -π ≤ z.2) ∧ (z.1 ≤ π ∧ z.2 ≤ π)) ↔ _
  tauto

private theorem cell_measurable : MeasurableSet cell := measurableSet_Icc

private theorem cell_bound (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hbd : ∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) : IntegrableOn f cell := by
  have ht : volume cell ≠ ⊤ := (isCompact_Icc.measure_lt_top).ne
  exact (integrableOn_const (C := B) ht).mono' hf hbd

private def offsets : Finset Mode :=
  ({-1,0,1} : Finset ℤ) ×ˢ ({-1,0,1} : Finset ℤ)

private theorem nine : offsets.card = 9 := by
  rw [offsets, Finset.card_product]
  norm_num

private theorem shift_coordinate {t : ℝ} (ht : |t| ≤ 2 * π) :
    ∃ j ∈ ({-1,0,1} : Finset ℤ), |t + 2 * π * j| ≤ π := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  by_cases hp : π < t
  · refine ⟨-1, by simp, ?_⟩
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [Real.pi_pos]
  by_cases hn : t < -π
  · refine ⟨1, by simp, ?_⟩
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [Real.pi_pos]
  refine ⟨0, by simp, ?_⟩
  simpa using abs_le.mpr ⟨le_of_not_gt hn, le_of_not_gt hp⟩

private theorem shift_cell {x y : Point} (hx : x ∈ cell) (hy : y ∈ cell) :
    ∃ j ∈ offsets, x + lattice j - y ∈ cell := by
  rw [cell_eq, mem_closedBall_zero_iff] at hx hy
  have ht : ‖x-y‖ ≤ 2 * π := by linarith [norm_sub_le x y]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at ht
  obtain ⟨j,hj,hj'⟩ := shift_coordinate ht.1
  obtain ⟨l,hl,hl'⟩ := shift_coordinate ht.2
  refine ⟨(j,l), Finset.mem_product.mpr ⟨hj,hl⟩, ?_⟩
  rw [cell_eq, mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    max_le_iff]
  change |x.1 + 2 * π * j - y.1| ≤ π ∧ |x.2 + 2 * π * l - y.2| ≤ π
  simpa [sub_add_eq_add_sub] using And.intro hj' hl'

private theorem tiled_control (hC : 0 ≤ C) (hp : Periodic k)
    (hk : ∀ z ∈ cell, ‖k z‖ ≤ C * singular α z)
    {x y : Point} (hx : x ∈ cell) (hy : y ∈ cell) :
    ‖k (x-y)‖ ≤ ∑ j ∈ offsets, C * singular α (x + lattice j - y) := by
  obtain ⟨j,hj,hcell⟩ := shift_cell hx hy
  have h := hk _ hcell
  rw [show x + lattice j - y = x - y + lattice j by abel, hp] at h
  rw [show x - y + lattice j = x + lattice j - y by abel] at h
  exact h.trans (Finset.single_le_sum (f := fun j ↦ C * singular α (x + lattice j - y))
    (fun i _ ↦ mul_nonneg hC (singular_nonneg _ _)) hj)

/-- The contribution of one periodic image, via zero extension of the datum. -/
private theorem single_image (hα : 0 < α) (h1 : α < 1)
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hB : 0 ≤ B) (hbd : ∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) (u : Point) :
    IntegrableOn (fun z ↦ ‖f z‖ * singular α (u-z)) cell ∧
    (∫ z in cell, ‖f z‖ * singular α (u-z)) ≤
      (8 / (1-α) + 1) * (B ^ ((1+α)/2) * (∫ z in cell, ‖f z‖) ^ ((1-α)/2)) := by
  let F := cell.indicator (fun z ↦ ‖f z‖)
  have hi : Integrable F := (integrable_indicator_iff cell_measurable).mpr (cell_bound hf hbd).norm
  have hF : ∀ᵐ z, ‖F z‖ ≤ B := by
    filter_upwards [(ae_restrict_iff' cell_measurable).mp hbd] with z hz
    by_cases hw : z ∈ cell
    · simpa [F, hw] using hz hw
    · simpa [F, hw] using hB
  obtain ⟨hint,hn⟩ := convolution_bound hα h1 (singular_measurable α).aestronglyMeasurable
    (show (0:ℝ) ≤ 1 by norm_num) (.of_forall fun z ↦ by
      rw [one_mul, Real.norm_of_nonneg (singular_nonneg _ _)]) hi hB hF u
  have heq : (fun z ↦ F (u - (u - z)) • singular α (u-z)) =
      cell.indicator (fun z ↦ ‖f z‖ * singular α (u-z)) := by
    funext z
    by_cases hz : z ∈ cell <;> simp [F,hz]
  have hnorm : (∫ z, ‖F z‖) = ∫ z in cell, ‖f z‖ := by
    rw [← integral_indicator cell_measurable]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ cell <;> simp [F,hz]
  have hcomp := hint.comp_sub_left u
  rw [heq, integrable_indicator_iff cell_measurable] at hcomp
  refine ⟨hcomp, (le_abs_self _).trans ?_⟩
  rw [← integral_sub_left_eq_self (fun z ↦ F (u-z) • singular α z) volume u,
    heq, integral_indicator cell_measurable, hnorm, one_mul, Real.norm_eq_abs] at hn
  exact hn

/-- Integration against the periodic kernel uses ordinary cell volume. -/
def velocity (k : Point → Point) (f : Field) (x : Point) : Point :=
  ∫ z in cell, f z • k (x-z)

/-- Lemma 6.2(c), torus version. No choice of representative of x is assumed.
Only the period lattice and the kernel bound from 6.2(a) are used. -/
theorem velocity_bound (hα : 0 < α) (h1 : α < 1)
    (hm : Measurable k) (hp : Periodic k)
    (hC : 0 ≤ C) (hk : ∀ z ∈ cell, ‖k z‖ ≤ C * singular α z)
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hB : 0 ≤ B) (hbd : ∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) (x : Point) :
    IntegrableOn (fun z ↦ f z • k (x-z)) cell ∧
    ‖velocity k f x‖ ≤ 9 * C * (8 / (1-α) + 1) *
      (B ^ ((1+α)/2) * (∫ z in cell, ‖f z‖) ^ ((1-α)/2)) := by
  obtain ⟨u,hu,j,hx⟩ := Gsqg.Quotient.exists_cell x
  let g := fun i : Mode ↦ fun z : Point ↦ C * (‖f z‖ * singular α (u + lattice i - z))
  have hgi (i) (_ : i ∈ offsets) : IntegrableOn (g i) cell :=
    (single_image hα h1 hf hB hbd (u + lattice i)).1.const_mul C
  have hi := integrable_finsetSum offsets hgi
  have hmj : ∀ᵐ z ∂volume.restrict cell, ‖f z • k (x-z)‖ ≤ ∑ i ∈ offsets, g i z := by
    filter_upwards [self_mem_ae_restrict cell_measurable] with z hz
    rw [norm_smul, hx, show u + lattice j - z = u - z + lattice j by abel, hp]
    refine (mul_le_mul_of_nonneg_left (tiled_control hC hp hk hu hz)
      (norm_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by unfold g; ring)
  have hmeas : AEStronglyMeasurable (fun z ↦ f z • k (x-z)) (volume.restrict cell) :=
    hf.smul (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine ⟨hi.mono' hmeas hmj, (norm_integral_le_of_norm_le hi hmj).trans ?_⟩
  rw [integral_finsetSum offsets hgi]
  calc
    _ ≤ ∑ _i ∈ offsets, C * ((8 / (1-α) + 1) *
        (B ^ ((1+α)/2) * (∫ z in cell, ‖f z‖) ^ ((1-α)/2))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      unfold g
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (single_image hα h1 hf hB hbd (u + lattice i)).2 hC
    _ = _ := by rw [Finset.sum_const, nine, nsmul_eq_mul]; push_cast; ring

/-- The cell is centrally symmetric, independent of how points on its
boundary are identified. -/
theorem velocity_odd (he : ∀ y, f (-y) = f y) (ho : ∀ y, k (-y) = -k y)
    (x : Point) : velocity k f (-x) = -velocity k f x := by
  unfold velocity
  rw [cell_eq]
  exact boxConvolve_odd he ho π x

private theorem odd_zero {v : Point → Point} (ho : ∀ y, v (-y) = -v y) : v 0 = 0 := by
  have h := ho 0
  rw [neg_zero] at h
  have he := congrArg Prod.fst h
  have hu := congrArg Prod.snd h
  ext <;> simp at he hu ⊢ <;> linarith

private theorem interpolate (hα : 0 < α) (h1 : α < 1)
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hB : 0 ≤ B) (hbd : ∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) :
    B ^ ((1+α)/2) * (∫ z in cell, ‖f z‖) ^ ((1-α)/2) ≤
    B * volume.real cell ^ ((1-α)/2) := by
  have h0 : 0 ≤ (1-α)/2 := by linarith
  have h2 : 0 ≤ (1+α)/2 := by linarith
  have hM : (∫ z in cell, ‖f z‖) ≤ volume.real cell * B := by
    have ht : volume cell ≠ ⊤ := (isCompact_Icc.measure_lt_top).ne
    have h := integral_mono_ae (cell_bound hf hbd).norm (integrableOn_const (C := B) ht) hbd
    rwa [setIntegral_const, smul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ norm_nonneg _) hM h0) (Real.rpow_nonneg hB _)).trans_eq ?_
  rw [Real.mul_rpow measureReal_nonneg hB, mul_comm (volume.real cell ^ _), ← mul_assoc,
    ← Real.rpow_add_of_nonneg hB h2 h0, show (1+α)/2 + (1-α)/2 = 1 by ring, Real.rpow_one]

/-- The singularity at zero is removable for bounds on an odd kernel, whose
value there has to be zero. Differentiability at zero is never assumed. -/
private theorem extend_size (hC : 0 ≤ C) (ho : ∀ z, k (-z) = -k z)
    (hk : ∀ z, z ≠ 0 → ‖z‖ ≤ 3*π/2 → ‖k z‖ ≤ C * singular α z)
    (z : Point) (hz : ‖z‖ ≤ π + π/2) : ‖k z‖ ≤ C * singular α z := by
  by_cases he : z = 0
  · rw [he, odd_zero ho, norm_zero]
    exact mul_nonneg hC (singular_nonneg _ _)
  · exact hk z he (by linarith)

/-- The two ranges in the proof of Lemma 6.2(d), respectively the derivative
estimate and the size estimate. There is no dependence on the datum. -/
def holderConstant (α C : ℝ) : ℝ :=
  max (C * (2 * (8 / (1-α)) * 3 ^ (1-α) + (1/2 : ℝ) ^ (-2-α) * (8/α)))
    (9 * C * (8 / (1-α) + 1) * volume.real cell ^ ((1-α)/2))

theorem holderConstant_pos (hα : 0 < α) (h1 : α < 1) (hC : 0 < C) :
    0 < holderConstant α C := by
  have : 0 < 1-α := by linarith
  unfold holderConstant
  apply lt_max_of_lt_left
  positivity

/-- Lemma 6.2(d) for every point of the plane. Only the bounds on the
central box of half-width 3π/2 are needed in addition to periodicity. -/
theorem velocity_holder (hα : 0 < α) (h1 : α < 1)
    (hm : Measurable k) (hp : Periodic k) (ho : ∀ z, k (-z) = -k z)
    (hC : 0 < C)
    (hk : ∀ z, z ≠ 0 → ‖z‖ ≤ 3*π/2 → ‖k z‖ ≤ C * singular α z)
    (hd : ∀ z, z ≠ 0 → ‖z‖ ≤ 3*π/2 → DifferentiableAt ℝ k z ∧
      ‖fderiv ℝ k z‖ ≤ C * radius z ^ (-2-α))
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hB : 0 ≤ B) (hbd : ∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B)
    (he : ∀ z, f (-z) = f z) (x : Point) :
    ‖velocity k f x‖ ≤ holderConstant α C * B * radius x ^ (1-α) := by
  have h0 : 0 < 1-α := by linarith
  have ht := holderConstant_pos hα h1 hC
  have hsize := extend_size hC.le ho hk
  by_cases hx : ‖x‖ ≤ π/2
  · have hv0 : velocity k f 0 = 0 := odd_zero (velocity_odd he ho)
    have hdiff : ∀ z, z ≠ 0 → ‖z‖ ≤ π + π/2 → DifferentiableAt ℝ k z ∧
        ‖fderiv ℝ k z‖ ≤ C * radius z ^ (-2-α) :=
      fun z hz hu ↦ hd z hz (by linarith)
    rw [cell_eq] at hf hbd
    have h := boxConvolve_difference hα h1 hC.le hm hsize hdiff hf hB hbd hx
    unfold boxConvolve at h
    rw [← cell_eq] at h
    unfold velocity at hv0
    rw [hv0, sub_zero] at h
    refine h.trans (mul_le_mul ?_ (Real.rpow_le_rpow (norm_nonneg _) (norm_le_radius x) h0.le)
      (by positivity) (mul_nonneg ht.le hB))
    rw [mul_assoc, mul_comm B]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  · have hcell : ∀ z ∈ cell, ‖k z‖ ≤ C * singular α z := by
      rw [cell_eq]
      exact fun z hz ↦ hsize z ((mem_closedBall_zero_iff.mp hz).trans (by linarith [Real.pi_pos]))
    have hr : 1 ≤ radius x := (show 1 ≤ ‖x‖ by linarith [Real.two_le_pi]).trans (norm_le_radius x)
    refine (velocity_bound hα h1 hm hp hC.le hcell hf hB hbd x).2.trans ?_
    refine (mul_le_mul_of_nonneg_left (interpolate hα h1 hf hB hbd) (by positivity)).trans ?_
    rw [mul_comm B, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hB).trans
      (le_mul_of_one_le_right (mul_nonneg ht.le hB) (Real.one_le_rpow hr h0.le))

end Gsqg.TorusKernel
