module

public import Gsqg.Plane.Increments
public import Gsqg.Plane.Local.Angular
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Distributional divergence of the centered field

For any bounded measurable density the velocity increment has zero
pairing with the differential of every Schwartz test function. The
cancellation is first carried out at each source point, using angular
invariance of the kernel and integration by parts for the subtracted
constant. An absolute integral estimate justifies the interchange.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane

variable {α M : ℝ} {h : E → ℝ}

private theorem directional_integrable (φ : Data) (v : E) :
    Integrable (fun x => fderiv ℝ φ x v) := by
  have hi : Integrable (fderiv ℝ φ) := (SchwartzMap.fderivCLM ℝ E ℝ φ).integrable
  exact hi.apply_continuousLinearMap v

theorem integral_schwartz_directional_eq_zero (φ : Data) (v : E) :
    (∫ x, fderiv ℝ φ x v) = 0 := by
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : E => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using directional_integrable φ v)
    (by simpa using (φ.integrable (μ := volume)))
    (fun _ _ => differentiableAt_const _) (fun x _ => (φ.smooth 1).differentiable (by simp) x)
  simpa using he

private theorem sublinear_growth (ha : 0 < α) (hu : α < 1) (x : E) :
    ‖x‖ ^ (1 - α) ≤ 1 + ‖x‖ := by
  rcases le_total ‖x‖ 1 with h | h
  · exact (Real.rpow_le_one (norm_nonneg _) h (sub_pos.mpr hu).le).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · exact (Real.rpow_le_rpow_of_exponent_le h (show 1 - α ≤ 1 by linarith)).trans
      (by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)

private def testIncrement (α : ℝ) (φ : Data) (p : E × E) : ℝ :=
  fderiv ℝ φ p.1 (kernelIncrement α p.1 0 p.2)

private theorem testIncrement_integrable (ha : 0 < α) (hu : α < 1) (φ : Data) :
    Integrable (testIncrement α φ) (volume.prod volume) := by
  have hm₁ : Measurable (fun p : E × E => kernelIncrement α p.1 0 p.2) :=
    ((measurable_kernel α).comp (measurable_fst.sub measurable_snd)).sub
      ((measurable_kernel α).comp (measurable_const.sub measurable_snd))
  have hm₂ : Measurable (testIncrement α φ) :=
    (continuous_fst.clm_apply continuous_snd :
      Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2)).measurable.comp
      (((measurable_fderiv ℝ φ).comp measurable_fst).prodMk hm₁)
  have hm : AEStronglyMeasurable (testIncrement α φ) (volume.prod volume) :=
    hm₂.aestronglyMeasurable
  have hi (x : E) : Integrable (fun y => testIncrement α φ (x,y)) :=
    (fderiv ℝ φ x).integrable_comp (kernelIncrement_integrable ha hu x 0)
  refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall hi, ?_⟩
  have hj : Integrable (fun x => ‖fderiv ℝ φ x‖) :=
    ((SchwartzMap.fderivCLM ℝ E ℝ φ).integrable (μ := volume)).norm
  have hk : Integrable (fun x => ‖x‖ * ‖fderiv ℝ φ x‖) := by
    simpa only [pow_one, norm_iteratedFDeriv_one] using
      (φ.integrable_pow_mul_iteratedFDeriv volume 1 1)
  refine ((hj.add hk).const_mul (incrementConstant α)).mono' hm.norm.integral_prod_right'
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine (integral_mono (hi x).norm
    ((kernelIncrement_integrable ha hu x 0).norm.const_mul ‖fderiv ℝ φ x‖)
    (fun z => (fderiv ℝ φ x).le_opNorm _)).trans ?_
  rw [integral_const_mul]
  have he := integral_norm_kernelIncrement_le ha hu x 0
  rw [sub_zero] at he
  refine (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left (sublinear_growth ha hu x) (incrementConstant_nonneg ha hu)))
      (norm_nonneg _)).trans_eq ?_
  simp only [Pi.add_apply]
  ring

private theorem testIncrement_integral_eq_zero (ha : 0 < α) (hu : α < 1) (φ : Data)
    (y : E) (hi : Integrable (fun x => testIncrement α φ (x,y))) :
    (∫ x, testIncrement α φ (x,y)) = 0 := by
  have hj := directional_integrable φ (kernel α (0 - y))
  have hk : Integrable (fun x => fderiv ℝ φ x (kernel α (x - y))) := by
    refine (hi.add hj).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, testIncrement, kernelIncrement, map_sub, sub_add_cancel]
  have he (z : E) : y - z - y = -z := by abel
  have ht : Integrable (fun z => fderiv ℝ φ (y - z) (kernel α z)) := by
    refine (hk.comp_sub_left y).neg.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.neg_apply, he, kernel_neg, map_neg, neg_neg]
  simp only [testIncrement, kernelIncrement, map_sub]
  rw [integral_sub hk hj, integral_schwartz_directional_eq_zero, sub_zero,
    ← integral_sub_left_eq_self (fun x => fderiv ℝ φ x (kernel α (x - y))) volume y]
  simp only [he, kernel_neg, map_neg, integral_neg, Local.angular_zero ha hu φ y ht, neg_zero]

/-- Absolute convergence and distributional incompressibility, with the
full Schwartz class as tests. -/
theorem centeredVelocity_divergence_free (ha : 0 < α) (hu : α < 1)
    (hm : Measurable h) (hb : ∀ z, ‖h z‖ ≤ M) (φ : Data) :
    Integrable (fun x => fderiv ℝ φ x (centeredVelocity α h x)) ∧
    (∫ x, fderiv ℝ φ x (centeredVelocity α h x)) = 0 := by
  let G (x y : E) := h y * testIncrement α φ (x,y)
  have hi := testIncrement_integrable ha hu φ
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (hi.norm.const_mul M).mono'
      ((hm.comp measurable_snd).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    change ‖h p.2 * testIncrement α φ p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have he : (fun x => fderiv ℝ φ x (centeredVelocity α h x)) =
      fun x => ∫ y, G x y := by
    funext x
    rw [centeredVelocity, ← (fderiv ℝ φ x).integral_comp_comm
      (smul_kernelIncrement_integrable ha hu hm hb x 0)]
    simp only [G, testIncrement, map_smul, smul_eq_mul]
  rw [he]
  refine ⟨hG.integral_prod_left, ?_⟩
  rw [integral_integral_swap hG, ← integral_zero E ℝ (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with y hy
  unfold G
  rw [integral_const_mul, testIncrement_integral_eq_zero ha hu φ y hy, mul_zero]

end Gsqg.Plane
