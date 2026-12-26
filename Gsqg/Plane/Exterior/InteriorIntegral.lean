module

public import Gsqg.Plane.Increments
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating exterior velocity increments

The hypotheses below require local integrability at order zero and a
common integrable majorant at each positive order. In particular the
individual untranslated velocity kernels need not be integrable at infinity.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Exterior

variable {U : Set E} (ho : IsOpen U) (F : E → E → E)
    (hs : ∀ x ∈ U, ∀ y, ContDiffAt ℝ ∞ (F y) x)
    (hi : ∀ n : ℕ, ∀ x ∈ U, Integrable (fun y => iteratedFDeriv ℝ n (F y) x))
    (hb : ∀ n : ℕ, ∃ w : E → ℝ, Integrable w ∧
      ∀ x ∈ U, ∀ y, ‖iteratedFDeriv ℝ (n+1) (F y) x‖ ≤ w y)

include ho hs hi hb

private theorem integral_derivative_step (n : ℕ) (x : E) (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ y, iteratedFDeriv ℝ n (F y) z)
      (∫ y, fderiv ℝ (iteratedFDeriv ℝ n (F y)) x) x := by
  let D := fun z y => iteratedFDeriv ℝ n (F y) z
  let D' := fun z y => fderiv ℝ (iteratedFDeriv ℝ n (F y)) z
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) E
  have hxU : U ∈ 𝓝 x := ho.mem_nhds hx
  obtain ⟨w, hw, hw'⟩ := hb n
  have hm : AEStronglyMeasurable (D' x) volume :=
    e.continuous.comp_aestronglyMeasurable (hi (n+1) x hx).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := D) (F' := D')
    hxU ?_ (hi n x hx) hm ?_ hw ?_
  · filter_upwards [hxU] with z hz
    exact (hi n z hz).aestronglyMeasurable
  · exact Eventually.of_forall fun y z hz =>
      (norm_fderiv_iteratedFDeriv).le.trans (hw' z hz y)
  · exact Eventually.of_forall fun y z hz =>
      ((hs z hz y).differentiableAt_iteratedFDeriv (by simp)).hasFDerivAt

/-- Differentiation under the integral on an open set, at every order.
The dominating function can depend on the order. -/
theorem iteratedFDeriv_integral_on_open (n : ℕ) (x : E) (hx : x ∈ U) :
    iteratedFDeriv ℝ n (fun z => ∫ y, F y z) x = ∫ y, iteratedFDeriv ℝ n (F y) x := by
  induction n generalizing x with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ E E).symm.toContinuousLinearEquiv
    exact (e.integral_comp_comm (fun y => F y x)).symm
  | succ n ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) E
    have hd := integral_derivative_step ho F hs hi hb n x hx
    have he : iteratedFDeriv ℝ n (fun z => ∫ y, F y z) =ᶠ[𝓝 x]
        (fun z => ∫ y, iteratedFDeriv ℝ n (F y) z) := by
      filter_upwards [ho.mem_nhds hx] with z hz
      exact ih z hz
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq, hd.fderiv]
    exact (e.symm.toContinuousLinearEquiv.integral_comp_comm
      (fun y => fderiv ℝ (iteratedFDeriv ℝ n (F y)) x)).symm

/-- The same domination gives smoothness of the integral on the open set. -/
theorem contDiffOn_integral_on_open :
    ContDiffOn ℝ ∞ (fun z => ∫ y, F y z) U := by
  apply contDiffOn_of_differentiableOn
  intro n _
  have hd : DifferentiableOn ℝ (fun z => ∫ y, iteratedFDeriv ℝ n (F y) z) U :=
    fun x hx => (integral_derivative_step ho F hs hi hb n x hx).differentiableAt.differentiableWithinAt
  apply hd.congr
  intro z hz
  rw [iteratedFDerivWithin_of_isOpen n ho hz]
  exact iteratedFDeriv_integral_on_open ho F hs hi hb n z hz

end Gsqg.Plane.Exterior
