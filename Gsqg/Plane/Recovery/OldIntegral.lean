module

public import Gsqg.Plane.Recovery.OldKernel
public import Gsqg.OldStrips

@[expose] public section

/-!
# Differentiation off the plateau

The centered integrand need only be integrable after subtracting its value
at a fixed base point. At positive derivative orders a common tail bound
suffices even though the centered scalar need not decay at infinity.
-/

noncomputable section

open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k c : Point → E} {f : Field} {U : Set Point} {x : Point}

/-- The base point subtraction is independent of the observation point. -/
theorem derivative (hU : IsOpen U) (hx : x ∈ U) (hf : Continuous f)
    (hk : ∀ y ∈ U, ∀ z, f z ≠ 0 → ContDiffAt ℝ ∞ k (y-z))
    {B : Point → ℝ} (hB : Integrable B)
    (hb : ∀ y ∈ U, ∀ z, ‖f z‖ * ‖fderiv ℝ k (y-z)‖ ≤ B z)
    (hi : ∀ y ∈ U, Integrable (fun z => f z • (k (y-z) - c z))) :
    HasFDerivAt (fun y => ∫ z, f z • (k (y-z) - c z))
      (∫ z, f z • fderiv ℝ k (x-z)) x := by
  let F (y z : Point) := f z • (k (y-z) - c z)
  let dF (y z : Point) := f z • fderiv ℝ k (y-z)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := dF)
    (hU.mem_nhds hx) ?_ (hi x hx) ?_ ?_ hB ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hi y hy).aestronglyMeasurable
  · exact hf.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun z y hy => by simpa only [dF, norm_smul] using hb y hy z
  · refine ae_of_all _ fun z y hy => ?_
    by_cases hz : f z = 0
    · simpa [F,dF,hz] using hasFDerivAt_const (𝕜 := ℝ) (0 : E) y
    have hh := ((hk y hy z hz).differentiableAt (by simp)).hasFDerivAt
    have hd := ((hh.comp (f := fun w => w-z) y
      (hasFDerivAt_sub_const z)).sub_const (c z)).const_smul (f z)
    rw [ContinuousLinearMap.comp_id] at hd
    exact hd

/-- The first derivative kernel and all its derivatives are integrable
against the bounded plateau defect. -/
theorem higher (hU : IsOpen U) (hx : x ∈ U) (hf : Continuous f)
    (hk : ∀ y ∈ U, ∀ z, f z ≠ 0 → ContDiffAt ℝ ∞ k (y-z))
    {B : ℕ → Point → ℝ} (hB : ∀ m, Integrable (B m))
    (hb : ∀ m, ∀ y ∈ U, ∀ z, ‖f z‖ * ‖iteratedFDeriv ℝ (m+1) k (y-z)‖ ≤ B m z)
    (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ z, f z • fderiv ℝ k (y-z)) x‖ ≤ ∫ z, B n z := by
  induction n generalizing E B with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    refine norm_integral_le_of_norm_le (hB 0) (ae_of_all _ (fun z => ?_))
    rw [norm_smul, ← norm_iteratedFDeriv_one]
    exact hb 0 x hx z
  | succ n ih =>
    have hk' (y) (hy : y ∈ U) (z) (hz : f z ≠ 0) :
        ContDiffAt ℝ ∞ (fderiv ℝ k) (y-z) :=
      (hk y hy z hz).fderiv_right (by simp)
    have hb' (m) (y) (hy : y ∈ U) (z) :
        ‖f z‖ * ‖iteratedFDeriv ℝ (m+1) (fderiv ℝ k) (y-z)‖ ≤ B (m+1) z := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (m+1) y hy z
    have hi (y) (hy : y ∈ U) :
        Integrable (fun z => f z • (fderiv ℝ k (y-z) - (0 : Point →L[ℝ] E))) := by
      simp only [sub_zero]
      apply (hB 0).mono' (hf.aestronglyMeasurable.smul
        ((measurable_fderiv ℝ k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      exact ae_of_all _ fun z => by
        change ‖f z • fderiv ℝ k (y-z)‖ ≤ B 0 z
        rw [norm_smul, ← norm_iteratedFDeriv_one]
        exact hb 0 y hy z
    have he : fderiv ℝ (fun y => ∫ z, f z • fderiv ℝ k (y-z)) =ᶠ[𝓝 x]
        fun y => ∫ z, f z • fderiv ℝ (fderiv ℝ k) (y-z) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simpa only [sub_zero] using
        (derivative (c := fun _ => 0) hU hy hf hk' (hB 1) (fun u hu z => by
          rw [← norm_iteratedFDeriv_one]
          exact hb' 0 u hu z) hi).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact ih hk' (fun m => hB (m+1)) hb'

end Integral

end Gsqg.Plane.Recovery.Old
