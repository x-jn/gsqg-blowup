module

public import Gsqg.Plane.Recovery.FarKernel
public import Gsqg.StripEstimate
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Convolution against transported densities and fixed indicators

Writing the scalar as a density puts every derivative on the remainder
kernel. The argument allows arbitrary compactly supported measurable
profiles in the unit interval. In particular no regularity is needed at
the boundary of the later strips' exclusion region.
-/

noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.Plane.Recovery.Far

open MovingFrame MixedDeriv StripGevrey StripTrace

variable {α C d : ℝ} {ρ : ℝ → ℝ} {f : Field} {k : Point → Point}

private def density (f : Field) : Measure Point :=
  volume.withDensity (fun y => ENNReal.ofReal (f y))

private theorem density_le (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    density f ≤ volume := by
  unfold density
  refine (withDensity_mono (μ := (volume : Measure Point)) (g := 1) ?_).trans_eq
    withDensity_one
  exact .of_forall fun y => (ENNReal.ofReal_le_ofReal (hu y).2).trans_eq ENNReal.ofReal_one

private theorem density_finite (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    density f (tsupport f) ≠ ⊤ :=
  ((density_le hu (tsupport f)).trans_lt
    (show IsCompact (tsupport f) from hk).measure_lt_top).ne

private theorem convolve_eq (hf : Measurable f) (hk : HasCompactSupport f)
    (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (k : Point → Point) :
    Kernel.convolve k f = fun x => ∫ y in tsupport f, k (x-y) ∂density f := by
  funext x
  rw [Kernel.convolve_eq,density,restrict_withDensity (show IsCompact (tsupport f) from hk).measurableSet,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hu _).1]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]).symm

private theorem derivative (hf : Measurable f) (hk : HasCompactSupport f)
    (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (hs : ContDiff ℝ ∞ k) (x : Point) :
    HasFDerivAt (Kernel.convolve k f)
      (∫ y in tsupport f, fderiv ℝ k (x-y) ∂density f) x := by
  let H (z y : Point) := k (z-y)
  have h : ContDiff ℝ 1 H.uncurry :=
    (hs.of_le (by simp)).comp (contDiff_fst.sub contDiff_snd)
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := H)
    (univ_mem : (Set.univ : Set Point) ∈ 𝓝 x) (show IsCompact (tsupport f) from hk)
    (density_finite hk hu) (Subset.rfl) h.contDiffOn
  have he (y : Point) : fderiv ℝ (fun z => H z y) x = fderiv ℝ k (x-y) := by
    have hd' := (hs.differentiable (by simp) (x-y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
    exact hd'.fderiv
  rw [convolve_eq hf hk hu]
  simp_rw [he] at hd
  exact hd

private theorem derivative_integrable (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1)
    (hs : ContDiff ℝ ∞ k) (x : Point) :
    IntegrableOn (fun y => fderiv ℝ k (x-y)) (tsupport f) (density f) := by
  have h : Continuous (fun y => fderiv ℝ k (x-y)) :=
    (hs.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  exact (h.continuousOn.integrableOn_compact (show IsCompact (tsupport f) from hk)).mono_measure
    (density_le hu)

theorem jet_convolve (hf : Measurable f) (hk : HasCompactSupport f)
    (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (hs : ContDiff ℝ ∞ k) (w : List (Fin 2)) :
    jet w (Kernel.convolve k f) = Kernel.convolve (jet w k) f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hw : ContDiff ℝ ∞ (jet w k) :=
      contDiff_iff_contDiffAt.mpr (fun _ => jet_smooth_at hs.contDiffAt w)
    funext x
    simp only [jet_cons,ih]
    rw [(derivative hf hk hu hw x).fderiv,
      ContinuousLinearMap.integral_apply (derivative_integrable hk hu hw x),
      convolve_eq hf hk hu]

theorem smooth (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d) (α ν : ℝ)
    (hf : Measurable f) (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    ContDiff ℝ ∞ (field α ρ d ν f) := by
  rw [field,convolve_eq hf hk hu]
  have h : ContDiff ℝ ∞ (fun p : Point × Point => kernel α ρ d (p.1-p.2)) :=
    (kernel_smooth hc hd α).comp (contDiff_fst.sub contDiff_snd)
  exact (ContDiff.parametric_integral (f := fun x y => kernel α ρ d (x-y))
    (show IsCompact (tsupport f) from hk) Subset.rfl (density_finite hk hu) h).const_smul ν

theorem free (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d) (α ν : ℝ)
    (hf : Measurable f) (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : Point) :
    Free (field α ρ d ν f) x := by
  have hs := kernel_smooth hc hd α
  have h := derivative hf hk hu hs x
  refine Free.smul ⟨h.differentiableAt,?_⟩ ν
  rw [h.fderiv,← StripTrace.trace.integral_comp_comm (derivative_integrable hk hu hs x)]
  exact integral_eq_zero_of_ae (.of_forall fun y => (kernel_free hc hd α (x-y)).zero)

theorem odd (he : ∀ x, ρ (-x) = ρ x) (ho : ∀ y, f (-y) = f y) (α d ν : ℝ) (x : Point) :
    field α ρ d ν f (-x) = -field α ρ d ν f x := by
  have h := convolution_odd MeasurableSet.univ (fun _ => by simp) ho (kernel_odd he α d) x
  simp only [StripTrace.convolution,Measure.restrict_univ] at h
  rw [field,Pi.smul_apply,Pi.smul_apply,Kernel.convolve_eq,Kernel.convolve_eq,h,smul_neg]

/-- A fixed indicator may have a rough boundary. A common compact support
of the unmasked profiles suffices for arbitrary parameter spaces. -/
theorem continuous_field {X : Type*} [TopologicalSpace X] {ν : X → ℝ}
    {f : X → Field} {K s : Set Point} (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d) (α : ℝ)
    (hν : Continuous ν) (hf : Continuous (fun p : X × Point => f p.1 p.2))
    (hK : IsCompact K) (hsub : ∀ p y, f p y ≠ 0 → y ∈ K) (hs : MeasurableSet s) :
    Continuous (fun p : X × Point => field α ρ d (ν p.1) (s.indicator (f p.1)) p.2) := by
  let H (p : X × Point) (y : Point) := f p.1 y • kernel α ρ d (p.2-y)
  have hH : Continuous H.uncurry :=
    (hf.comp ((continuous_fst.fst).prodMk continuous_snd)).smul
      ((kernel_smooth hc hd α).continuous.comp (continuous_fst.snd.sub continuous_snd))
  have hI : Continuous (fun p => ∫ y in s, H p y) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (f := H) hK hH.continuousOn
    intro p y _ hy
    have h : f p.1 y = 0 := by_contra fun hn => hy (hsub _ _ hn)
    simp only [H,h,zero_smul]
  refine ((hν.comp continuous_fst).smul hI).congr ?_
  intro p
  change ν p.1 • (∫ y in s, H p y) = _
  rw [field,Pi.smul_apply,Kernel.convolve_eq,← integral_indicator hs]
  apply congrArg (fun z : Point => ν p.1 • z)
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ s <;> simp [hy,H]

end Gsqg.Plane.Recovery.Far
