module

public import Gsqg.Plane.Kernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Angular cancellation for the planar kernel

The derivative of a rotated translate paired with the radial weight is
exactly the divergence integrand. Subtracting the centre value before
rotation yields an integrable primitive on every ball, including at the
singularity. The calculation never differentiates the singular kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace Gsqg.Plane.Local

variable {α : ℝ}

private def spin (s : ℝ) (z : E) : E := Real.cos s • z + Real.sin s • rot z

private theorem spin_norm (s : ℝ) (z : E) : ‖spin s z‖ = ‖z‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  congr 1
  simp only [spin, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  calc
    _ = (Real.sin s ^ 2 + Real.cos s ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

private def turn (s : ℝ) : E ≃ₗᵢ[ℝ] E :=
  ({ toFun := spin s
     map_add' := by
       intro x y
       have he : rot (x+y) = rot x + rot y := rotLI.map_add x y
       rw [spin, spin, spin, he, smul_add, smul_add]
       abel
     map_smul' := by
       intro c x
       simp only [spin, rot_smul, RingHom.id_apply, smul_add]
       rw [smul_comm (Real.cos s) c, smul_comm (Real.sin s) c]
     norm_map' := spin_norm s } : E →ₗᵢ[ℝ] E).toLinearIsometryEquiv rfl

private theorem turn_zero (z : E) : turn 0 z = z := by
  change spin 0 z = z
  simp [spin]

private theorem turn_deriv (s : ℝ) (z : E) :
    HasDerivAt (fun t => turn t z) (rot (turn s z)) s := by
  refine (((Real.hasDerivAt_cos s).smul_const z).add
    ((Real.hasDerivAt_sin s).smul_const (rot z))).congr_deriv ?_
  change _ = rot (spin s z)
  ext i
  fin_cases i <;> simp [spin,rot]
  ring

private def radial (α : ℝ) (z : E) := α * rieszConstant α * ‖z‖ ^ (-2-α)

private theorem radial_kernel (α : ℝ) (z : E) :
    kernel α z = radial α z • (-rot z) := by
  simp only [kernel,radial,neg_mul,neg_smul,smul_neg]

private def centered (α : ℝ) (f : Data) (x z : E) := radial α z * (f (x-z) - f x)

private theorem centered_measurable (α : ℝ) (f : Data) (x : E) :
    Measurable (centered α f x) :=
  (measurable_const.mul (measurable_id.norm.pow_const _)).mul
    ((f.continuous.measurable.comp (measurable_const.sub measurable_id)).sub measurable_const)

private theorem centered_bound (α : ℝ) (f : Data) (x z : E) :
    ‖centered α f x z‖ ≤ SchwartzMap.seminorm ℝ 0 1 f * ‖kernel α z‖ := by
  have h := f.norm_sub_le_seminorm_mul_norm ℝ (x := x) (y := x-z)
  rw [sub_right_comm, sub_self, zero_sub, norm_neg] at h
  rw [centered, norm_mul, radial_kernel, norm_smul, norm_neg, norm_rot, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private def angular (α : ℝ) (f : Data) (x z : E) :=
  fderiv ℝ f (x-z) (kernel α z)

private theorem centered_deriv (α : ℝ) (f : Data) (x z : E) (s : ℝ) :
    HasDerivAt (fun t => centered α f x (turn t z)) (angular α f x (turn s z)) s := by
  have h := ((f.smooth 1).differentiable (by simp) (x - turn s z)).hasFDerivAt
  have hd := (h.comp_hasDerivAt s ((turn_deriv s z).const_sub x)).sub_const (f x)
  simp only [centered, angular, radial_kernel, radial, LinearIsometryEquiv.norm_map,
    map_smul, smul_eq_mul]
  exact hd.const_mul _

private theorem angular_bound (α : ℝ) (f : Data) (x z : E) (s : ℝ) :
    ‖angular α f x (turn s z)‖ ≤ SchwartzMap.seminorm ℝ 0 1 f * ‖kernel α z‖ := by
  refine ((fderiv ℝ f (x - turn s z)).le_opNorm (kernel α (turn s z))).trans ?_
  have he : ‖kernel α (turn s z)‖ = ‖kernel α z‖ := by
    simp only [kernel, norm_smul, norm_rot, LinearIsometryEquiv.norm_map]
  rw [he]
  exact mul_le_mul_of_nonneg_right (f.norm_fderiv_le_seminorm ℝ _) (norm_nonneg _)


private theorem angular_zero_ball (ha : 0 < α) (hb : α < 1)
    (f : Data) (x : E) (hi : Integrable (angular α f x)) (R : ℝ) :
    (∫ z in ball (0 : E) R, angular α f x z) = 0 := by
  let μ := volume.restrict (ball (0 : E) R)
  let H := centered α f x
  let G := angular α f x
  have hH : Integrable H μ :=
    ((kernel_integrableOn_ball ha hb R).norm.const_mul (SchwartzMap.seminorm ℝ 0 1 f)).mono'
      (centered_measurable α f x).aestronglyMeasurable (.of_forall (centered_bound α f x))
  have hG : Integrable G μ := hi.restrict
  have hdz := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => H (turn t z)) (F' := fun t z => G (turn t z))
    (μ := μ) (s := univ) (x₀ := (0 : ℝ))
    (bound := fun z => SchwartzMap.seminorm ℝ 0 1 f * ‖kernel α z‖) univ_mem
    (.of_forall fun t => ((centered_measurable α f x).comp
      (turn t).continuous.measurable).aestronglyMeasurable)
    (by simpa only [turn_zero] using hH)
    (by simpa only [turn_zero] using hG.aestronglyMeasurable)
    (.of_forall fun z t _ => angular_bound α f x z t)
    ((kernel_integrableOn_ball ha hb R).norm.const_mul _)
    (.of_forall fun z t _ => centered_deriv α f x z t)
  have hc (t : ℝ) : (∫ z, H (turn t z) ∂μ) = ∫ z, H z ∂μ := by
    unfold μ
    rw [← (turn t).measurePreserving.setIntegral_image_emb
      (turn t).toHomeomorph.measurableEmbedding H, (turn t).image_ball, map_zero]
  have h := hdz.2
  simp only [hc, turn_zero] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (∫ z, H z ∂μ))

/-- Cancellation against the derivative of a translated Schwartz datum.
Absolute convergence is used only for passage from balls to the plane. -/
theorem angular_zero (ha : 0 < α) (hb : α < 1) (f : Data) (x : E)
    (hi : Integrable (fun z => fderiv ℝ f (x-z) (kernel α z))) :
    (∫ z, fderiv ℝ f (x-z) (kernel α z)) = 0 := by
  have hi' : Integrable (angular α f x) := hi
  have hc := tendsto_setIntegral_of_monotone
    (μ := (volume : Measure E)) (f := angular α f x)
    (s := fun n : ℕ => ball (0 : E) n) (fun _ => measurableSet_ball)
    (fun _ _ hn => ball_subset_ball (by exact_mod_cast hn))
    hi'.integrableOn
  rw [iUnion_ball_nat, setIntegral_univ] at hc
  simp only [angular_zero_ball ha hb f x hi] at hc
  exact tendsto_nhds_unique hc tendsto_const_nhds

end Gsqg.Plane.Local
