module

public import Gsqg.HeatBound
public import Gsqg.TorusConvolution

@[expose] public section

/-!
# The velocity kernel on the torus

Lemma 6.2(a). Differentiate the heat kernel first, integrate its small-time
part on the plane in L¹ and periodize. The long-time part is given by a
smooth Fourier series. The two components of the resulting periodic kernel
give the prescribed velocity on all bounded measurable data.
-/

noncomputable section
open MeasureTheory Set Real
open scoped Real ENNReal ContDiff ComplexConjugate
namespace Gsqg.HeatVelocity
open HeatKernel HeatBound TorusConvolution

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α : ℝ} {v : Point}
public abbrev timeMeasure := volume.restrict (Ioc (0:ℝ) 1)
private abbrev spaceMeasure := volume.restrict cell

/-- The short-time derivative, prior to periodization. -/
def shortPlane (α : ℝ) (v z : Point) : ℝ :=
  ∫ t in Ioc (0:ℝ) 1, t ^ (-α/2) * heatD t v z

private theorem integrand_measurable (α : ℝ) (v : Point) : Measurable
    (fun p : ℝ × Point ↦ p.1 ^ (-α/2) * heatD p.1 v p.2) := by
  unfold heatD heat Kernel.radius
  fun_prop

theorem shortPlane_measurable (α : ℝ) (v : Point) : Measurable (shortPlane α v) :=
  ((integrand_measurable α v).stronglyMeasurable.integral_prod_left'
    (μ := timeMeasure)).measurable

theorem shortPlane_odd (α : ℝ) (v z : Point) :
    shortPlane α v (-z) = -shortPlane α v z := by
  have he (t : ℝ) : heatD t v (-z) = -heatD t v z := by
    simp only [heatD, heat, Kernel.radius, Prod.fst_neg, Prod.snd_neg, neg_sq]
    ring
  simp only [shortPlane, he, mul_neg, integral_neg]

theorem integrable_short_product (h1 : α < 1) (hv : UnitDirection v) :
    Integrable (fun p : ℝ × Point ↦ p.1 ^ (-α/2) * heatD p.1 v p.2)
      (timeMeasure.prod volume) := by
  have hm := (integrand_measurable α v).aestronglyMeasurable
    (μ := timeMeasure.prod volume)
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact (heatD_integrable ht.1 hv).1.const_mul _
  · have hi : Integrable (fun t : ℝ ↦ t ^ (-α/2 - 1/2)) timeMeasure := by
      rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    refine (hi.const_mul 2).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have ht' : 0 < t := ht.1
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    simp_rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _), integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (heatD_integrable ht' hv).2
      (Real.rpow_nonneg ht'.le _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_sub ht']
    ring

theorem shortPlane_integrable (h1 : α < 1) (hv : UnitDirection v) :
    Integrable (shortPlane α v) :=
  (integrable_short_product h1 hv).integral_prod_right

def periodize (g : Field) (z : Point) := ∑' j, g (z + lattice j)

theorem periodize_measurable {g : Field} (hm : Measurable g) : Measurable (periodize g) :=
  Measurable.tsum (fun _ ↦ hm.comp (measurable_id.add measurable_const))

theorem periodize_integrable {g : Field} (hm : Measurable g) (hi : Integrable g) :
    IntegrableOn (periodize g) cell := by
  have hs := (unfold_integral hi).1
  let F := fun (j : Mode) (z : Point) ↦ g (z + lattice j)
  have hF (j : Mode) : Integrable (F j) spaceMeasure :=
    (hi.comp_add_right (lattice j)).integrableOn
  have hsum : (∑' j, ∫⁻ z, ‖F j z‖ₑ ∂spaceMeasure) ≠ ⊤ := by
    have he (j : Mode) : ∫⁻ z, ‖F j z‖ₑ ∂spaceMeasure =
        ‖∫ z, ‖F j z‖ ∂spaceMeasure‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hF j).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg (fun z ↦ abs_nonneg (F j z)))]
      simp only [coe_nnNorm, Real.norm_eq_abs]
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  have he (j : Mode) : AEMeasurable (‖F j ·‖ₑ) spaceMeasure := (hF j).1.eNorm
  rw [← lintegral_tsum he] at hsum
  exact ⟨(periodize_measurable hm).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) (lt_top_iff_ne_top.mpr hsum)⟩

theorem periodize_periodic (g : Field) : Periodic (periodize g) := by
  intro x j
  have he (l : Mode) : lattice (j + l) = lattice j + lattice l := by
    ext <;> simp [lattice, mul_add]
  unfold periodize
  simpa only [Equiv.coe_addLeft, he, add_assoc] using
    (Equiv.addLeft j).tsum_eq (fun l ↦ g (x + lattice l))

theorem periodize_odd {g : Field} (ho : ∀ z, g (-z) = -g z) (z : Point) :
    periodize g (-z) = -periodize g z := by
  unfold periodize
  rw [← (Equiv.neg Mode).tsum_eq (fun j ↦ g (-z + lattice j)), ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  have h : -z + lattice (-j) = -(z + lattice j) := by
    ext <;> simp [lattice, add_comm]
  rw [Equiv.neg_apply, h, ho]

theorem periodize_transform {g : Field} (hi : Integrable g) (k : Mode) :
    transform (periodize g) k = ∫ z, (g z : ℂ) * Shift.phase k z := by
  have hi' : Integrable (fun z ↦ (g z : ℂ) * Shift.phase k z) := by
    refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
      (Shift.continuous_phase k).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simp [phase_norm]
  rw [← (unfold_integral hi').2]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [phase_periodic k z, periodize, Complex.ofReal_tsum, tsum_mul_right]


def short (α : ℝ) (v : Point) := periodize (shortPlane α v)

theorem short_integrable (h1 : α < 1) (hv : UnitDirection v) :
    IntegrableOn (short α v) cell :=
  periodize_integrable (shortPlane_measurable α v) (shortPlane_integrable h1 hv)

theorem short_transform (h1 : α < 1) (hv : UnitDirection v) (k : Mode) :
    transform (short α v) k = (↑(Constant.angle k v) * Complex.I) *
      ((∫ t in Ioc (0:ℝ) 1, t ^ (-α/2) * response k t : ℝ) : ℂ) := by
  let F := fun (t : ℝ) (z : Point) ↦ ((t ^ (-α/2) * heatD t v z : ℝ) : ℂ) * Shift.phase k z
  have hi := integrable_short_product h1 hv
  have hF : Integrable (Function.uncurry F) (timeMeasure.prod volume) := by
    refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
      ((Shift.continuous_phase k).comp continuous_snd).aestronglyMeasurable) ?_
    exact .of_forall fun p ↦ by simp [Function.uncurry, F, phase_norm]
  rw [short, periodize_transform (shortPlane_integrable h1 hv)]
  simp_rw [shortPlane, ← integral_complex_ofReal, ← integral_mul_const]
  rw [← integral_integral_swap hF, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ ?_)
  simp only [F, Complex.ofReal_mul, mul_assoc]
  rw [integral_const_mul, heatD_transform ht.1 hv k]
  by_cases hk : k = 0
  · simp [hk, Constant.angle_apply]
  rw [response, ite_eq_right hk]
  ring

/-- Fourier coefficients of the directional derivative of the large-time term. -/
def longCoeff (α : ℝ) (v : Point) (k : Mode) : ℂ :=
  ↑(Constant.angle k v) * Complex.I * HeatPotential.longCoeff α k

theorem long_moments (hα : 0 < α) (h1 : α < 1) (v : Point) :
    Synthesis.Moments (longCoeff α v) := by
  intro n
  refine ((HeatPotential.long_moments hα h1 (n+1)).mul_right ‖v‖).of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (Synthesis.weight_pos k).le _) (norm_nonneg _)) ?_
  intro k
  have ha := ((Constant.angle k).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (Synthesis.angle_le k) (norm_nonneg v))
  simp only [longCoeff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, pow_succ]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    (pow_nonneg (Synthesis.weight_pos k).le n)) ?_
  exact le_of_eq (by ring)

private theorem longCoeff_neg (α : ℝ) (v : Point) (k : Mode) :
    longCoeff α v (-k) = -longCoeff α v k := by
  have he : energy (-k) = energy k := by simp [energy]
  simp [longCoeff, Constant.angle_apply, HeatPotential.longCoeff, response, he]
  ring

theorem long_symmetric (α : ℝ) (v : Point) : Synthesis.Symmetric (longCoeff α v) := by
  intro k
  simp only [longCoeff, map_mul, Complex.conj_ofReal, Complex.conj_I,
    HeatPotential.longCoeff_symmetric α k]
  have h : Constant.angle (-k) v = -Constant.angle k v := by
    simp [Constant.angle_apply]
    ring
  rw [h, Complex.ofReal_neg, neg_mul, mul_neg]

def long (α : ℝ) (v : Point) : Field := Synthesis.realSeries (longCoeff α v)

theorem long_smooth (hα : 0 < α) (h1 : α < 1) (v : Point) : SmoothPeriodic (long α v) :=
  ⟨Synthesis.realSeries_smooth (long_moments hα h1 v), Synthesis.realSeries_periodic _⟩

theorem long_odd (α : ℝ) (v z : Point) : long α v (-z) = -long α v z := by
  unfold long Synthesis.realSeries Synthesis.series
  rw [← Complex.neg_re]
  apply congrArg Complex.re
  refine Eq.trans ((Equiv.neg Mode).tsum_eq (fun k ↦ longCoeff α v k * Synthesis.basis k (-z))).symm ?_
  rw [← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have hb : Synthesis.basis (-k) (-z) = Synthesis.basis k z := by
    simp [Synthesis.basis, Synthesis.character, Constant.angle_apply]
  rw [Equiv.neg_apply, hb, longCoeff_neg, neg_mul]

theorem long_transform (hα : 0 < α) (h1 : α < 1) (v : Point) (k : Mode) :
    transform (long α v) k = (↑(Constant.angle k v) * Complex.I) *
      ((∫ t in Ioi (1:ℝ), t ^ (-α/2) * response k t : ℝ) : ℂ) := by
  apply smul_right_injective ℂ (show ((2*π)^2)⁻¹ ≠ (0:ℝ) by positivity)
  dsimp only
  rw [← mul_smul_comm]
  exact Synthesis.coefficient (long_symmetric α v) (long_moments hα h1 v).summable k


/-- Directional component of the normalized derivative. -/
def component (α : ℝ) (v z : Point) : ℝ :=
  (Gamma (1-α/2))⁻¹ * (short α v z + long α v z)

theorem component_periodic (α : ℝ) (v : Point) : Periodic (component α v) := by
  intro x j
  simp only [component, short, periodize_periodic _ x j, long, Synthesis.realSeries_periodic _ x j]

theorem component_odd (α : ℝ) (v z : Point) : component α v (-z) = -component α v z := by
  simp only [component, short, periodize_odd (shortPlane_odd α v), long_odd]
  ring

theorem component_measurable (hα : 0 < α) (h1 : α < 1) (v : Point) :
    Measurable (component α v) :=
  measurable_const.mul ((periodize_measurable (shortPlane_measurable α v)).add
    (long_smooth hα h1 v).1.continuous.measurable)

private theorem long_integrable (hα : 0 < α) (h1 : α < 1) (v : Point) :
    IntegrableOn (long α v) cell :=
  (long_smooth hα h1 v).1.continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem component_integrable (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v) :
    IntegrableOn (component α v) cell :=
  ((short_integrable h1 hv).add (long_integrable hα h1 v)).const_mul _

private theorem phase_integrable {g : Field} (hi : IntegrableOn g cell) (k : Mode) :
    IntegrableOn (fun z ↦ (g z : ℂ) * Shift.phase k z) cell := by
  refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
    (Shift.continuous_phase k).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  simp [phase_norm]

theorem component_transform (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v) (k : Mode) :
    transform (component α v) k = (↑(Constant.angle k v) * Complex.I) * symbol α k := by
  have he : transform (component α v) k = ((Gamma (1-α/2))⁻¹ : ℝ) •
      (transform (short α v) k + transform (long α v) k) := by
    simp only [transform, component, Complex.ofReal_mul, Complex.ofReal_add,
      mul_assoc, add_mul, Complex.real_smul]
    rw [integral_const_mul, integral_add (phase_integrable (short_integrable h1 hv) k)
      (phase_integrable (long_integrable hα h1 v) k)]
  obtain ⟨hi,h⟩ := symbol_eq h1 k
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))] at h
  rw [he, short_transform h1 hv, long_transform hα h1, ← h]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add]
  ring

/-- The angular torus kernel has the two rows of J in their prescribed order. -/
def kernel (α : ℝ) (z : Point) : Point :=
  (component α (0,-1) z, component α (1,0) z)

theorem kernel_periodic (α : ℝ) : Periodic (kernel α) := by
  intro z j
  simp only [kernel, component_periodic α _ z j]

theorem kernel_odd (α : ℝ) (z : Point) : kernel α (-z) = -kernel α z := by
  exact Prod.ext (component_odd α _ z) (component_odd α _ z)

theorem kernel_measurable (hα : 0 < α) (h1 : α < 1) : Measurable (kernel α) :=
  (component_measurable hα h1 _).prodMk (component_measurable hα h1 _)

private theorem west_unit : UnitDirection (0,-1) := by simp [UnitDirection]
private theorem north_unit : UnitDirection (1,0) := by simp [UnitDirection]

theorem kernel_integrable (hα : 0 < α) (h1 : α < 1) : IntegrableOn (kernel α) cell :=
  (component_integrable hα h1 west_unit).prodMk (component_integrable hα h1 north_unit)

theorem kernel_first (hα : 0 < α) (h1 : α < 1) (k : Mode) :
    transform (fun z ↦ (kernel α z).1) k = -(k.2 : ℂ) * Complex.I * symbol α k := by
  simpa [Constant.angle_apply, kernel] using component_transform hα h1 west_unit k

theorem kernel_second (hα : 0 < α) (h1 : α < 1) (k : Mode) :
    transform (fun z ↦ (kernel α z).2) k = (k.1 : ℂ) * Complex.I * symbol α k := by
  simpa [Constant.angle_apply, kernel] using component_transform hα h1 north_unit k

theorem kernel_divergence_free (hα : 0 < α) (h1 : α < 1) (k : Mode) :
    (k.1 : ℂ) * transform (fun z ↦ (kernel α z).1) k +
      k.2 * transform (fun z ↦ (kernel α z).2) k = 0 := by
  rw [kernel_first hα h1, kernel_second hα h1]
  ring

theorem convolution_exists {f : Field} {B : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hbd : ∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) (x : Point) :
    IntegrableOn (fun y ↦ f y • kernel α (x-y)) cell :=
  integrable_velocity (kernel_measurable hα h1) (kernel_periodic α) (kernel_odd α)
    (kernel_integrable hα h1) hf hbd x

/-- The torus convolution with this fixed kernel realizes in:eq for every
bounded measurable initial field. This also includes the zero Fourier mode. -/
theorem velocity_law {f : Field} {B : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hbd : ∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) :
    VelocityLaw α f (TorusKernel.velocity (kernel α) f) :=
  TorusConvolution.velocity_law (kernel_measurable hα h1) (kernel_periodic α) (kernel_odd α)
    (kernel_integrable hα h1) (kernel_first hα h1) (kernel_second hα h1) hf hbd


theorem velocity_periodic (α : ℝ) (f : Field) :
    Periodic (TorusKernel.velocity (kernel α) f) := by
  intro x k
  simp only [TorusKernel.velocity, ← sub_add_eq_add_sub, kernel_periodic α _ k]

private theorem bounded_periodic {f : Field} (hc : Continuous f) (hp : Periodic f) :
    ∃ B, ∀ x, ‖f x‖ ≤ B := by
  have hcell : IsCompact cell := isCompact_Icc
  obtain ⟨B,hB⟩ := hcell.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B,fun x ↦ ?_⟩
  obtain ⟨y,hy,k,rfl⟩ := Gsqg.Quotient.exists_cell x
  rw [hp]
  exact hB y hy

/-- Move the translation to the continuous datum, so domination uses one
fixed L¹ function independent of the evaluation point. -/
theorem velocity_continuous {f : Field} (hα : 0 < α) (h1 : α < 1)
    (hc : Continuous f) (hp : Periodic f) :
    Continuous (TorusKernel.velocity (kernel α) f) := by
  obtain ⟨B,hB⟩ := bounded_periodic hc hp
  let F := fun (x y : Point) ↦ f (x+y) • (-kernel α y)
  have hm (x : Point) : AEStronglyMeasurable (F x) spaceMeasure :=
    (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable.smul
      (kernel_measurable hα h1).neg.aestronglyMeasurable
  have hb (x : Point) : ∀ᵐ y ∂spaceMeasure, ‖F x y‖ ≤ B * ‖kernel α y‖ := by
    refine .of_forall fun y ↦ ?_
    rw [show F x y = _ from rfl, norm_smul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hi := (kernel_integrable hα h1).norm.const_mul B
  have he : TorusKernel.velocity (kernel α) f = fun x ↦ ∫ y in cell, F x y := by
    funext x
    have hper : Periodic (F x) := by
      intro z j
      simp only [F, ← add_assoc, hp _ j, kernel_periodic α z j]
    rw [← integral_sub_right hper (hi.mono' (hm x) (hb x)) x]
    unfold TorusKernel.velocity
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [F, add_sub_cancel, ← kernel_odd, neg_sub])
  rw [he]
  exact continuous_of_dominated hm hb hi (.of_forall fun y ↦
    (hc.comp (continuous_id.add continuous_const)).smul continuous_const)

/-- Pointwise identity with the Fourier series velocity on smooth data. -/
theorem velocity_eq_synthesis {f : Field} (hα : 0 < α) (h1 : α < 1)
    (hf : SmoothPeriodic f) : TorusKernel.velocity (kernel α) f = Synthesis.velocity α f := by
  have h2 : α ≤ 2 := by linarith
  obtain ⟨B,hB⟩ := bounded_periodic hf.1.continuous hf.2
  exact FourierUnique.velocity_unique (velocity_continuous hα h1 hf.1.continuous hf.2)
    (Synthesis.velocity_smooth h2 hf).continuous (velocity_periodic α f)
    (Synthesis.velocity_periodic α f)
    (velocity_law hα h1 hf.1.continuous.aestronglyMeasurable (.of_forall hB))
    (Synthesis.velocity_law h2 hf)

end Gsqg.HeatVelocity
