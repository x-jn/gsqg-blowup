module

public import Gsqg.FrozenKernel
public import Gsqg.GaussianTail

@[expose] public section

/-!
# Horizontal transform of the plane potential, fr:setting and fr:G

At a finite truncation radius we use the interval length to estimate the
absolute integral and justify Fubini. Only after integrating horizontally
do we use cancellation to obtain a majorant independent of the radius.
This also covers the line through the singularity.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology

namespace Gsqg.FrozenTransform
open HeatKernel FrozenKernel GaussianTail

variable {α κ t ρ R : ℝ}

/-- A time majorant with cap R. The factor near zero gains half a power. -/
def major (α R t : ℝ) := t ^ (-α/2-1) * min R √(4*π*t)

theorem major_integrable (hα : 0 < α) (h1 : α < 1) (hR : 0 ≤ R) :
    IntegrableOn (major α R) (Ioi 0) := by
  have hm : Measurable (major α R) := by unfold major; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-α/2-1+1/2)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    refine (hi.const_mul √(4*π)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have ht' : 0 < t := ht.1
    rw [major, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    rw [sqrt_mul (by positivity), sqrt_eq_rpow t, rpow_add ht']
    ring
  · have hi := integrableOn_Ioi_rpow_of_lt (show -α/2-1 < -1 by linarith) zero_lt_one
    refine (hi.mul_const R).mono' hm.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [major, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

def weight (α v t : ℝ) := t ^ (-α/2-1) * D v t

def oscillation (κ t r : ℝ) := exp (-(r^2)/(4*t)) * cos (κ*r)

def integrand (α κ v t r : ℝ) := weight α v t * oscillation κ t r

theorem weight_nonneg (ht : 0 < t) (α v : ℝ) : 0 ≤ weight α v t :=
  mul_nonneg (rpow_nonneg ht.le _) (D_pos _ _).le

theorem weight_le (ht : 0 < t) (α v : ℝ) : weight α v t ≤ t ^ (-α/2-1) :=
  mul_le_of_le_one_right (rpow_nonneg ht.le _) (D_le_one ht v)

/-- The absolute integral uses the length bound, without taking advantage
of oscillation. -/
theorem absolute_bound (κ : ℝ) (hρ : 0 ≤ ρ) (ht : 0 < t) :
    (∫ r in Icc (-ρ) ρ, ‖oscillation κ t r‖) ≤ min (2*ρ) √(4*π*t) := by
  obtain ⟨hi,he⟩ := gaussian_mass ht
  have hc : Continuous (oscillation κ t) := by unfold oscillation; fun_prop
  have hb (r : ℝ) : ‖oscillation κ t r‖ ≤ exp (-(r^2)/(4*t)) := by
    rw [oscillation, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  refine (integral_mono (hc.norm.continuousOn.integrableOn_compact isCompact_Icc)
    hi.integrableOn hb).trans (le_min ?_ ?_)
  · have hu (r : ℝ) : exp (-(r^2)/(4*t)) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    refine (integral_mono hi.integrableOn (integrableOn_const isCompact_Icc.measure_ne_top)
      hu).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Icc_of_le (neg_le_self hρ), smul_eq_mul]
    ring
  · exact (setIntegral_le_integral hi (ae_of_all _ fun _ => (exp_pos _).le)).trans_eq he

theorem integrable_product (hα : 0 < α) (h1 : α < 1) (hρ : 0 ≤ ρ) (κ v : ℝ) :
    Integrable (Function.uncurry (integrand α κ v))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Icc (-ρ) ρ))) := by
  have hm : Measurable (Function.uncurry (integrand α κ v)) := by
    unfold Function.uncurry integrand weight D oscillation
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun t => ?_
    have hc : Continuous (integrand α κ v t) := by unfold integrand oscillation; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  · refine (major_integrable hα h1 (show 0 ≤ 2*ρ by positivity)).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Function.uncurry, integrand, norm_mul, Real.norm_of_nonneg (weight_nonneg ht α v),
      integral_const_mul]
    exact mul_le_mul (weight_le ht α v) (absolute_bound κ hρ ht)
      (integral_nonneg fun _ => norm_nonneg _) (rpow_nonneg (le_of_lt ht) _)

theorem split_heat (ht : 0 < t) (α κ v r : ℝ) :
    t ^ (-α/2) * heat t (r,v) * cos (κ*r) =
      (4*π)⁻¹ * integrand α κ v t r := by
  rw [heat, radius_sq, integrand, weight, D, oscillation, rpow_sub_one ht.ne']
  have he : -((r^2+v^2)/(4*t)) = -(v^2/4/t) + -(r^2)/(4*t) := by ring
  rw [he, exp_add]
  ring

/-- A finite transform can be evaluated by first integrating in the
horizontal variable. The point (0,0) is immaterial for the outer integral. -/
theorem truncated (hα : 0 < α) (h1 : α < 1) (hρ : 0 ≤ ρ) (κ v : ℝ) :
    (∫ r in Icc (-ρ) ρ, coefficient α * Kernel.radius (r,v) ^ (-α) * cos (κ*r)) =
      (Gamma (1-α/2))⁻¹ * ((4*π)⁻¹ * ∫ t in Ioi 0, weight α v t * J κ ρ t) := by
  have he (t : ℝ) : weight α v t * J κ ρ t =
      ∫ r in Icc (-ρ) ρ, integrand α κ v t r := by
    rw [J, ← integral_const_mul]
    rfl
  simp_rw [he]
  rw [integral_integral_swap (integrable_product hα h1 hρ κ v),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ))] with r hr
  have hz : (r,v) ≠ (0 : Point) := fun h => hr (congrArg Prod.fst h)
  rw [← (planar_potential hα hz).2, mul_assoc, ← integral_mul_const,
    ← integral_const_mul (4*π)⁻¹]
  refine congrArg (fun x => (Gamma (1-α/2))⁻¹ * x) ?_
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  exact split_heat ht α κ v r

theorem limit_density (ht : 0 < t) (α κ v : ℝ) :
    weight α v t * (√(4*π*t) * exp (-(κ^2)*t)) =
      (2*√π) * density α κ v t := by
  rw [weight, density, F, s, neg_mul, sqrt_mul (by positivity), sqrt_mul (by norm_num),
    show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num, sqrt_eq_rpow t,
    show (1-α)/2 - 1 = -α/2 - 1 + 1/2 by ring, rpow_add ht]
  ring

theorem limit_integral (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    Tendsto (fun ρ => ∫ t in Ioi 0, weight α v t * J κ ρ t) atTop
      (𝓝 ((2*√π) * ∫ t in Ioi 0, density α κ v t)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (major α (2/κ))
    ?_ ?_ (major_integrable hα h1 (by positivity)) ?_
  · exact Eventually.of_forall fun ρ =>
      (show Measurable (weight α v) by unfold weight D; fun_prop).aestronglyMeasurable.mul
        (J_measurable κ ρ).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with ρ hρ
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (weight_nonneg ht α v), Real.norm_eq_abs]
    exact mul_le_mul (weight_le ht α v) (J_bound hk hρ ht)
      (abs_nonneg _) (rpow_nonneg (le_of_lt ht) _)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [← limit_density ht]
    exact (J_limit κ ht).const_mul _

theorem horizontal_scale : (4*π)⁻¹ * (2*√π) = (2*√π)⁻¹ := by
  have hp := Real.sqrt_pos.mpr pi_pos
  field_simp
  nlinarith [Real.sq_sqrt pi_pos.le]

/-- The positive horizontal Fourier frequency of the plane kernel is
exactly the one-dimensional heat kernel of fr:G. -/
theorem horizontal_limit (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    Tendsto (fun ρ => ∫ r in Icc (-ρ) ρ,
      coefficient α * Kernel.radius (r,v) ^ (-α) * cos (κ*r)) atTop (𝓝 (G α κ v)) := by
  have hl := ((limit_integral hα h1 hk v).const_mul ((4*π)⁻¹)).const_mul ((Gamma (1-α/2))⁻¹)
  rw [← mul_assoc ((4*π)⁻¹), horizontal_scale, ← mul_assoc, ← mul_inv_rev,
    ← A, ← G_eq hk] at hl
  exact hl.congr' ((eventually_ge_atTop 0).mono fun ρ hρ => (truncated hα h1 hρ κ v).symm)

/-- At frequency zero the constant is subtracted before integrating. -/
def difference (α v t r : ℝ) :=
  t ^ (-α/2) * heat t (r,0) - t ^ (-α/2) * heat t (r,v)

theorem difference_eq (ht : 0 < t) (α v r : ℝ) :
    difference α v t r =
      (4*π)⁻¹ * ((weight α 0 t - weight α v t) * exp (-(r^2)/(4*t))) := by
  have h (w : ℝ) := split_heat ht α 0 w r
  simp only [zero_mul, cos_zero, mul_one, integrand, oscillation] at h
  rw [difference, h, h]
  ring

theorem difference_nonneg (ht : 0 < t) (α v r : ℝ) : 0 ≤ difference α v t r := by
  rw [difference_eq ht, weight, weight, D_zero, ← mul_sub]
  have hd := sub_nonneg.mpr (D_le_one ht v)
  positivity

theorem difference_row (ht : 0 < t) (α v : ℝ) :
    Integrable (difference α v t) ∧
      (∫ r, difference α v t r) = (2*√π)⁻¹ * correction α v t := by
  rw [show difference α v t = _ from funext (difference_eq ht α v)]
  obtain ⟨hi,he⟩ := gaussian_mass ht
  refine ⟨(hi.const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, he, sub_mul]
  have h (w : ℝ) := limit_density ht α 0 w
  simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, exp_zero, mul_one,
    density, F_zero] at h
  rw [h, h, D_zero, mul_one, ← mul_sub, ← mul_assoc, horizontal_scale, correction]
  ring

theorem difference_integrable (hα : 0 < α) (h1 : α < 1) (v : ℝ) :
    Integrable (Function.uncurry (difference α v))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (Function.uncurry (difference α v)) := by
    unfold Function.uncurry difference heat Kernel.radius
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (difference_row ht α v).1
  · refine ((correction_int hα h1 v).const_mul (2*√π)⁻¹).congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    simp_rw [Function.uncurry, Real.norm_of_nonneg (difference_nonneg ht α v _)]
    exact (difference_row ht α v).2.symm

/-- The renormalized plane transform at horizontal frequency zero. The
subtracted kernel is absolutely integrable on the entire horizontal line. -/
theorem horizontal_zero (hα : 0 < α) (h1 : α < 1) (v : ℝ) :
    Integrable (fun r : ℝ => coefficient α * Kernel.radius (r,0) ^ (-α) -
      coefficient α * Kernel.radius (r,v) ^ (-α)) ∧
    (∫ r : ℝ, coefficient α * Kernel.radius (r,0) ^ (-α) -
      coefficient α * Kernel.radius (r,v) ^ (-α)) = -G α 0 v := by
  have hi := difference_integrable hα h1 v
  have hae : (fun r : ℝ => (Gamma (1-α/2))⁻¹ * ∫ t in Ioi 0, difference α v t r) =ᵐ[volume]
      (fun r => coefficient α * Kernel.radius (r,0) ^ (-α) -
        coefficient α * Kernel.radius (r,v) ^ (-α)) := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with r hr
    have hz (w : ℝ) : (r,w) ≠ (0 : Point) := fun h => hr (congrArg Prod.fst h)
    obtain ⟨hi₀, he₀⟩ := planar_potential hα (hz 0)
    obtain ⟨hi₁, he₁⟩ := planar_potential hα (hz v)
    simp only [difference, integral_sub hi₀ hi₁, mul_sub, he₀, he₁]
  refine ⟨(hi.integral_prod_right.const_mul _).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_const_mul, ← integral_integral_swap hi]
  have he : (∫ t in Ioi 0, ∫ r, difference α v t r) =
      (2*√π)⁻¹ * ∫ t in Ioi 0, correction α v t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    exact fun t ht => (difference_row ht α v).2
  rw [he, ← mul_assoc, ← mul_inv_rev, ← A, G, ite_eq_left rfl, neg_mul, neg_neg]

/-- The exact absolute integral used for Fubini in nl:Uform and nl:N0.
The integrand has a fixed sign away from the origin. -/
theorem horizontal_zero_abs (hα : 0 < α) (h1 : α < 1) (v : ℝ) :
    (∫ r : ℝ, ‖coefficient α * Kernel.radius (r,v) ^ (-α) -
      coefficient α * Kernel.radius (r,0) ^ (-α)‖) = C α * |v| ^ (1-α) := by
  refine Eq.trans ?_ ((horizontal_zero hα h1 v).2.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with r hr
    have hp : 0 < Kernel.radius (r,0) := Kernel.radius_pos fun h => hr (congrArg Prod.fst h)
    have hle : Kernel.radius (r,0) ≤ Kernel.radius (r,v) := by
      unfold Kernel.radius
      simpa using Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v) : r^2 ≤ r^2+v^2)
    rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hp hle (neg_nonpos.mpr hα.le)) (coefficient_pos hα h1).le))]
  · rw [G_zero_mode hα h1, neg_mul, neg_neg]

/-- Identification of the constant g₀ in nl:Uform with the heat integral
constant in fr:G, with the plane normalization of ou:ker. -/
theorem g0_eq_C (hα : 0 < α) (h1 : α < 1) :
    coefficient α * (∫ r : ℝ, |r| ^ (-α) - (1+r^2) ^ (-α/2)) = C α := by
  rw [← integral_const_mul]
  refine Eq.trans ?_ ((horizontal_zero hα h1 1).2.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [mul_sub, Kernel.radius, Kernel.radius, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Real.sqrt_sq_eq_abs, one_pow, add_comm (r^2), rpow_div_two_eq_sqrt (-α) (by positivity : 0 ≤ 1+r^2)]
  · rw [G_zero_mode hα h1, abs_one, one_rpow, mul_one, neg_neg]

end Gsqg.FrozenTransform
