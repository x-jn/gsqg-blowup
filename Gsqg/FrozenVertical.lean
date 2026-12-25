module

public import Gsqg.FrozenPositive
public import Gsqg.GaussianTail

@[expose] public section

/-!
# The vertical Fourier multiplier in (fr:setting)

We use unnormalised forward angular transforms, as in Lemma (fr:kernels)(v).
The multiplier is integrable in the heat-time representation before any
oscillatory factors are used. Its mass is κ^(α-2).
-/

noncomputable section
open MeasureTheory Set Real
open scoped Real

namespace Gsqg.FrozenVertical
open FrozenKernel FrozenPositive

variable {α κ t : ℝ}

def waveDensity (α κ ω t v : ℝ) : ℂ := wave ω v * density α κ v t

theorem heat_transform (ht : 0 < t) (ω : ℝ) :
    (∫ v, wave ω v * (D v t : ℂ)) = (√(4*π*t) * F ω t : ℝ) := by
  have h := GaussianTail.integral_complex (-ω) ht
  simp only [neg_sq, Complex.ofReal_neg, mul_neg, neg_mul] at h
  rw [F, ← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [wave, D, show -(v^2/4/t) = -(v^2)/(4*t) by ring]
  simp only [neg_mul]

theorem heat_integral (ht : 0 < t) :
    Integrable (fun v => D v t) ∧ (∫ v, D v t) = √(4*π*t) := by
  have h (v : ℝ) : D v t = exp (-(v^2)/(4*t)) := by
    rw [D, show -(v^2/4/t) = -(v^2)/(4*t) by ring]
  simp_rw [h]
  exact GaussianTail.gaussian_mass ht

theorem normalize (ht : 0 < t) (α κ ω : ℝ) :
    (t ^ (s α - 1) * F κ t) * (√(4*π*t) * F ω t) =
      (2*√π) * (t ^ (-α/2) * exp (-((κ^2+ω^2)*t))) := by
  rw [F, F, show -((κ^2+ω^2)*t) = -(κ^2*t) + -(ω^2*t) by ring, exp_add,
    sqrt_mul (by positivity), sqrt_mul (by norm_num),
    show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
    sqrt_eq_rpow t, show -α/2 = (s α - 1) + 1/2 by unfold s; ring, rpow_add ht]
  ring

theorem waveDensity_integral (ht : 0 < t) (α κ ω : ℝ) :
    (∫ v, waveDensity α κ ω t v) =
      ((2*√π) * (t ^ (-α/2) * exp (-((κ^2+ω^2)*t))) : ℝ) := by
  have h (v : ℝ) : waveDensity α κ ω t v =
      (↑(t ^ (s α - 1) * F κ t) : ℂ) * (wave ω v * (D v t : ℂ)) := by
    rw [waveDensity, density, Complex.ofReal_mul]
    ring
  simp_rw [h, integral_const_mul, heat_transform ht, ← Complex.ofReal_mul, normalize ht]

theorem waveDensity_norm (ht : 0 < t) (α κ ω v : ℝ) :
    ‖waveDensity α κ ω t v‖ = density α κ v t := by
  rw [waveDensity, norm_mul, norm_wave, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (density_pos ht _ _ _).le]

theorem waveDensity_int (h1 : α < 1) (hk : 0 < κ) (ω : ℝ) :
    Integrable (Function.uncurry (waveDensity α κ ω)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (Function.uncurry (waveDensity α κ ω)) := by
    unfold Function.uncurry waveDensity density F D wave
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    refine ((heat_integral ht).1.const_mul (t ^ (s α - 1) * F κ t)).mono'
      (by unfold Function.uncurry waveDensity density F D wave; fun_prop) ?_
    exact ae_of_all _ (fun v => (waveDensity_norm ht _ _ _ v).le)
  · refine (((HeatKernel.fractional_power h1 (sq_pos_of_pos hk)).1.integrable.const_mul
      (2*√π))).congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have he := normalize ht α κ 0
    simp only [F_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at he
    simp only [Function.uncurry, waveDensity_norm ht, density, integral_const_mul,
      (heat_integral ht).2, he]

/-- The identity uses the actual jointly integrable product on the heat half-line
and the entire vertical axis. -/
theorem transform_G (h1 : α < 1) (hk : 0 < κ) (ω : ℝ) :
    transform (fun v => (G α κ v : ℂ)) ω =
      ((κ^2+ω^2) ^ (-1+α/2) : ℝ) := by
  have h (v : ℝ) : wave ω v * G α κ v =
      (A α : ℂ) * ∫ t in Ioi 0, waveDensity α κ ω t v := by
    rw [G_eq hk, Complex.ofReal_mul, ← integral_complex_ofReal, mul_left_comm]
    simp only [waveDensity, integral_const_mul]
  have hpos : 0 < κ^2+ω^2 := by positivity
  rw [transform]
  simp_rw [h]
  rw [integral_const_mul, ← integral_integral_swap (waveDensity_int h1 hk ω)]
  have hb : (∫ t in Ioi 0, ∫ v, waveDensity α κ ω t v) =
      (∫ t : ℝ in Ioi 0, (((2*√π) * (t ^ (-α/2) * exp (-((κ^2+ω^2)*t))) : ℝ) : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => waveDensity_integral ht _ _ _)
  rw [hb, integral_complex_ofReal, integral_const_mul, ← Complex.ofReal_mul,
    ← (HeatKernel.fractional_power h1 hpos).2]
  congr 1
  rw [A, mul_inv, mul_comm (2 * √π)⁻¹, ← mul_assoc, inv_mul_cancel_right₀ (by positivity)]

theorem mass_G (h1 : α < 1) (hk : 0 < κ) :
    Integrable (G α κ) ∧ (∫ v, G α κ v) = κ ^ (α-2) := by
  have he := transform_G h1 hk 0
  simp only [transform, wave, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    integral_complex_ofReal, Complex.ofReal_inj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at he
  rw [← Real.rpow_natCast_mul hk.le, Nat.cast_ofNat, show 2*(-1 + α/2) = α-2 by ring] at he
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  exact (rpow_pos_of_pos hk _).ne he

variable {f : ℝ → ℂ}

def convolution (α κ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, f y * G α κ (x-y)

theorem convolution_joint (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (hf : Integrable f) :
    Integrable (fun z : ℝ × ℝ => f z.2 * G α κ (z.1-z.2)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2 * G α κ (z.1-z.2)) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_snd.mul ((G_continuous hα h1 hk.le).comp
      (continuous_fst.sub continuous_snd)).ofReal.aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  constructor
  · have h : Integrable (fun x => (G α κ x : ℂ)) := (mass_G h1 hk).1.ofReal
    filter_upwards with y
    exact (h.comp_sub_right y).const_mul (f y)
  · simp_rw [norm_mul, Complex.norm_real, integral_const_mul,
      integral_sub_right_eq_self (fun t => ‖G α κ t‖)]
    exact hf.norm.mul_const _

theorem convolution_int (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (hf : Integrable f) :
    Integrable (convolution α κ f) := (convolution_joint hα h1 hk hf).integral_prod_left

theorem convolution_pointwise (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (hf : Integrable f)
    (x : ℝ) : Integrable (fun y => f y * G α κ (x-y)) := by
  have hc : Continuous (fun y : ℝ => G α κ (x-y)) :=
    (G_continuous hα h1 hk.le).comp (continuous_const.sub continuous_id)
  refine (hf.norm.mul_const (g α * κ ^ (α-1))).mono'
    (hf.aestronglyMeasurable.mul hc.ofReal.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (G_high hα h1 hk _) (norm_nonneg _)

private theorem wave_mul (ω x y : ℝ) : wave ω x = wave ω (x-y) * wave ω y := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The convolution operator on L¹ has the indicated multiplier, without
any torus-volume factors. -/
theorem convolution_transform (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (hf : Integrable f)
    (ω : ℝ) : transform (convolution α κ f) ω =
      (↑((κ^2+ω^2) ^ (-1+α/2)) : ℂ) * transform f ω := by
  let H := fun x y : ℝ => wave ω x * (f y * G α κ (x-y))
  have hJ := convolution_joint hα h1 hk hf
  have hH : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine hJ.norm.mono' (AEStronglyMeasurable.mul
      ((show Continuous (wave ω) by unfold wave; fun_prop).comp continuous_fst).aestronglyMeasurable
      hJ.aestronglyMeasurable) ?_
    exact .of_forall fun z => by simp [Function.uncurry, H]
  have h (y : ℝ) : (∫ x, H x y) = transform (fun v => (G α κ v : ℂ)) ω * (wave ω y * f y) := by
    rw [transform, ← integral_sub_right_eq_self (fun v => wave ω v * G α κ v) y,
      ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [H]
    rw [wave_mul ω x y]
    ring
  have he : transform (convolution α κ f) ω = ∫ x, ∫ y, H x y := by
    simp only [H, integral_const_mul, convolution, transform]
  rw [he, integral_integral_swap hH]
  simp_rw [h, transform_G h1 hk, integral_const_mul]
  rfl

end Gsqg.FrozenVertical
