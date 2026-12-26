module

public import Gsqg.Plane.Recovery.FarKernel
public import Gsqg.Plane.Recovery.KernelBase
public import Gsqg.GevreyBump
public import Mathlib.Analysis.Convolution

@[expose] public section

/-!
# The exact plane split

All three convolutions are absolutely convergent. The interior of the
exclusion rectangle contributes the original singular kernel. On its
complement both the smooth remainder and the cutoff kernel occur.
-/

noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.Plane.Recovery.Far

open HeatAnalytic (plane)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α C d : ℝ} {ρ : ℝ → ℝ} {f : Field} {s : Set Point}

theorem plane_local (hα : 0 < α) (h1 : α < 1) : LocallyIntegrable (plane α) := by
  rw [plane_potential α (GevreyBump.cutoff.plateau 0 (by norm_num))]
  exact Kernel.velocity_locallyIntegrable α _ hα h1
    (GevreyBump.cutoff.smooth.of_le (by simp))
    (fun r hr => GevreyBump.cutoff.support r hr.le) le_rfl

theorem integrable_pairing {k : Point → Point} (hl : LocallyIntegrable k)
    (hf : Measurable f) (hk : HasCompactSupport f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) (z : Point) :
    Integrable (fun y => f y • k (z-y)) := by
  rw [← integrable_comp_sub_left (fun y => f y • k (z-y)) z]
  simp only [sub_sub_cancel]
  let g : Field := fun y => f (z-y)
  have hg : HasCompactSupport g := hk.comp_homeomorph (Homeomorph.subLeft z)
  have hm : Measurable g := hf.comp (measurable_const.sub measurable_id)
  have hi : IntegrableOn (fun y => g y • k y) (tsupport g) :=
    (hl.integrableOn_isCompact hg.isCompact).integrable.bdd_smul B hm.aestronglyMeasurable
      (.of_forall fun y => hb (z-y))
  exact hi.integrable_of_forall_notMem_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]

private theorem unit_norm (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (y : Point) : ‖f y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hu y).1]
  exact (hu y).2

theorem plane_integrable (hα : 0 < α) (h1 : α < 1) (hf : Measurable f)
    (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (z : Point) :
    Integrable (fun y => f y • plane α (z-y)) :=
  integrable_pairing (plane_local hα h1) hf hk (unit_norm hu) z

theorem far_integrable (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d) (α : ℝ) (hf : Measurable f)
    (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (z : Point) :
    Integrable (fun y => f y • kernel α ρ d (z-y)) :=
  integrable_pairing (kernel_smooth hc hd α).continuous.locallyIntegrable hf hk (unit_norm hu) z

theorem cutoff_integrable (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (hd : 0 < d) (hf : Measurable f) (hk : HasCompactSupport f)
    (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (z : Point) :
    Integrable (fun y => f y • VelocityPhysical.cutoff α ρ d (z-y)) :=
  integrable_pairing (Kernel.velocity_locallyIntegrable α _ hα h1
    (hc.smooth.of_le (by simp)) (fun r hr => hc.support r hr.le)
    (inv_pos.mpr hd).le) hf hk (unit_norm hu) z

theorem indicator_compact (hk : HasCompactSupport f) (s : Set Point) :
    HasCompactSupport (s.indicator f) := by
  apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
  intro y hy
  refine subset_tsupport f (fun hz => hy ?_)
  by_cases h : y ∈ s <;> simp [h,hz]

theorem indicator_unit (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (s : Set Point) (y : Point) :
    s.indicator f y ∈ Icc (0:ℝ) 1 := by
  by_cases h : y ∈ s
  · rw [indicator_of_mem h]; exact hu y
  · rw [indicator_of_notMem h]; exact ⟨le_rfl,zero_le_one⟩

theorem indicator_even (ho : ∀ y, f (-y) = f y) (hs : ∀ y, -y ∈ s ↔ y ∈ s) (y : Point) :
    s.indicator f (-y) = s.indicator f y := by
  by_cases h : y ∈ s
  · rw [indicator_of_mem ((hs y).mpr h),indicator_of_mem h,ho]
  · rw [indicator_of_notMem (mt (hs y).mp h),indicator_of_notMem h]

theorem split (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (hd : 0 < d) (hf : Measurable f) (hk : HasCompactSupport f)
    (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (z : Point) :
    Kernel.convolve (plane α) f z =
      Kernel.convolve (kernel α ρ d) f z +
      Kernel.convolve (VelocityPhysical.cutoff α ρ d) f z := by
  rw [Kernel.convolve_eq,Kernel.convolve_eq,Kernel.convolve_eq,
    ← integral_add (far_integrable hc hd α hf hk hu z)
      (cutoff_integrable hα h1 hc hd hf hk hu z)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← smul_add,kernel,Pi.sub_apply,sub_add_cancel]

theorem split_late (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (hd : 0 < d) (hf : Measurable f) (hk : HasCompactSupport f)
    (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (hs : MeasurableSet s) (z : Point) :
    Kernel.convolve (plane α) f z =
      Kernel.convolve (plane α) (s.indicator f) z +
      Kernel.convolve (kernel α ρ d) (sᶜ.indicator f) z +
      Kernel.convolve (VelocityPhysical.cutoff α ρ d) (sᶜ.indicator f) z := by
  rw [add_assoc,← split hα h1 hc hd (hf.indicator hs.compl)
    (indicator_compact hk sᶜ) (indicator_unit hu sᶜ) z]
  have hi {t : Set Point} (ht : MeasurableSet t) :=
    plane_integrable hα h1 (hf.indicator ht) (indicator_compact hk t) (indicator_unit hu t) z
  rw [Kernel.convolve_eq,Kernel.convolve_eq,Kernel.convolve_eq,← integral_add (hi hs) (hi hs.compl)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ s <;> simp [hy]

/-- Joint continuity on arbitrary topological parameter spaces requires
only a common compact support and joint continuity of the profiles. -/
theorem continuous_plane {X : Type*} [TopologicalSpace X] {f : X → Field} {K : Set Point}
    (hα : 0 < α) (h1 : α < 1) (hf : Continuous (fun p : X × Point => f p.1 p.2))
    (hK : IsCompact K) (hsub : ∀ p y, f p y ≠ 0 → y ∈ K) :
    Continuous (fun p : X × Point => Kernel.convolve (plane α) (f p.1) p.2) := by
  have h := continuousOn_convolution_right_with_param
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Point)).flip (s := (univ : Set X)) (g := f) hK
    (fun p y _ hy => by_contra fun hn => hy (hsub p y hn))
    (plane_local hα h1) hf.continuousOn
  rw [univ_prod_univ,continuousOn_univ] at h
  exact h

theorem continuous_K {X : Type*} [TopologicalSpace X] {f : X → Field} {K : Set Point}
    (hα : 0 < α) (h1 : α < 1) (hf : Continuous (fun p : X × Point => f p.1 p.2))
    (hK : IsCompact K) (hsub : ∀ p y, f p y ≠ 0 → y ∈ K) :
    Continuous (fun p : X × Point => Local.K α (f p.1) p.2) := by
  simp only [K_eq]
  exact continuous_plane hα h1 hf hK hsub

end Gsqg.Plane.Recovery.Far
