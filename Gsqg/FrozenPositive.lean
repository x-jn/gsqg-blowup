module

public import Gsqg.FrozenKernel
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Strict quadratic-form ordering of the frozen kernels

Lemma (fr:kernels)(v). The test function is complex-valued. We use angular
Fourier variables. Parseval on an interval containing the essential support
supplies a nonzero Fourier value. Gaussian inversion then gives strict
positivity at every heat time. Both changes of order are justified by an
integrable majorant on the full product.
-/

noncomputable section
open MeasureTheory Set Filter Gsqg.FrozenKernel
open scoped Real ComplexConjugate ComplexOrder

namespace Gsqg.FrozenPositive

variable {f : ℝ → ℂ} {α κ κ' t : ℝ}

def wave (ω x : ℝ) : ℂ := Complex.exp (-Complex.I * ω * x)

def transform (f : ℝ → ℂ) (ω : ℝ) : ℂ := ∫ x, wave ω x * f x

@[simp] theorem norm_wave (ω x : ℝ) : ‖wave ω x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem continuous_transform (hf : Integrable f) : Continuous (transform f) := by
  refine continuous_of_dominated (F := fun ω x => wave ω x * f x)
    (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · intro ω
    exact (show Continuous (wave ω) by unfold wave; fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · intro ω
    filter_upwards with x
    simp
  · filter_upwards with x
    unfold wave
    fun_prop

/-- The support condition only concerns an a.e. representative. -/
def CompactAE (f : ℝ → ℂ) : Prop :=
  ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x, x ∉ K → f x = 0

theorem CompactAE.interval (hs : CompactAE f) :
    ∃ a b : ℝ, a < b ∧ ∀ᵐ x, x ∉ Ioc a b → f x = 0 := by
  obtain ⟨K, hK, hz⟩ := hs
  obtain ⟨l, hl⟩ := hK.bddBelow
  obtain ⟨u, hu⟩ := hK.bddAbove
  refine ⟨min l 0 - 1, max u 0, ?_, ?_⟩
  · linarith [min_le_right l (0:ℝ), le_max_right u (0:ℝ)]
  filter_upwards [hz] with x hx hn
  apply hx
  intro hxK
  apply hn
  exact ⟨by linarith [min_le_left l (0:ℝ), show l ≤ x from hl hxK],
    (show x ≤ u from hu hxK).trans (le_max_left _ _)⟩

theorem CompactAE.integrable (hs : CompactAE f) (hm : MemLp f 2 volume) : Integrable f := by
  obtain ⟨a, b, _, hz⟩ := hs.interval
  have hi : IntegrableOn f (Ioc a b) := (hm.restrict (Ioc a b)).integrable (by norm_num)
  exact hi.integrable_of_ae_notMem_eq_zero hz

theorem exists_transform_ne (hs : CompactAE f) (hm : MemLp f 2 volume)
    (hn : ¬ f =ᵐ[volume] 0) : ∃ ω, transform f ω ≠ 0 := by
  obtain ⟨a, b, hab, hz⟩ := hs.interval
  by_contra! hz'
  have he (n : ℤ) : AddCircle.fourierCoeffOn hab f n = 0 := by
    have hchar (x : ℝ) : AddCircle.fourier (-n) (x : AddCircle (b-a)) =
        wave (2*π*n/(b-a)) x := by
      rw [AddCircle.fourier_coe_apply, wave]
      congr 1
      push_cast
      ring
    rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hab.le]
    simp_rw [hchar, smul_eq_mul]
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    · rw [← transform, hz', smul_zero]
    · filter_upwards [hz] with x hx h
      rw [hx h, mul_zero]
  have hp := AddCircle.tsum_sq_fourierCoeffOn hab (hm.restrict (Ioc a b))
  simp only [he, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero, intervalIntegral.integral_of_le hab.le, smul_eq_mul] at hp
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero] at hp
  · have h0 := (mul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero (sub_pos.mpr hab).ne')
    have hsq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖)
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)).mp h0
    apply hn
    filter_upwards [hsq] with x hx
    simpa using hx
  · filter_upwards [hz] with x hx h
    simp [hx h]

def quad (f : ℝ → ℂ) (K : ℝ → ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, conj (f p.1) * K (p.1 - p.2) * f p.2

theorem quad_scale (f K : ℝ → ℂ) (c : ℂ) :
    quad f (fun v => c * K v) = c * quad f K := by
  unfold quad
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  ring

/-- Fubini for any kernel family with a common integrable envelope in
the mixing parameter. In particular this controls absolute convergence
of the quadratic-form integral after mixing. -/
theorem mix {μ : Measure ℝ} [SFinite μ] (hf : Integrable f) (hm : Measurable f)
    (B : ℝ → ℝ → ℂ) (hb : Measurable (Function.uncurry B))
    (g : ℝ → ℝ) (hg : Integrable g μ)
    (hbnd : ∀ᵐ t ∂μ, ∀ v, ‖B t v‖ ≤ g t) :
    Integrable (fun t => quad f (B t)) μ ∧
    Integrable (fun p : ℝ × ℝ => conj (f p.1) * (∫ t, B t (p.1-p.2) ∂μ) * f p.2) ∧
    quad f (fun v => ∫ t, B t v ∂μ) = ∫ t, quad f (B t) ∂μ := by
  let H := fun (p : ℝ × ℝ) (t : ℝ) => conj (f p.1) * B t (p.1-p.2) * f p.2
  have hi : Integrable (Function.uncurry H) ((volume : Measure (ℝ × ℝ)).prod μ) := by
    have hff : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * ‖f p.2‖) := by
      rw [Measure.volume_eq_prod]
      exact hf.norm.mul_prod hf.norm
    refine (hff.mul_prod hg).mono' ?_ ?_
    · have hb' : Measurable (fun q : (ℝ × ℝ) × ℝ => B q.2 (q.1.1-q.1.2)) :=
        hb.comp (measurable_snd.prodMk (measurable_fst.fst.sub measurable_fst.snd))
      apply Measurable.aestronglyMeasurable
      exact ((Complex.continuous_conj.measurable.comp (hm.comp measurable_fst.fst)).mul hb').mul
        (hm.comp measurable_fst.snd)
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hbnd] with q hq
      simp only [Function.uncurry, H, norm_mul, Complex.norm_conj]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hq _) (by positivity)
  refine ⟨hi.integral_prod_right, ?_, ?_⟩
  · simpa only [Function.uncurry, H, integral_mul_const, integral_const_mul] using
      hi.integral_prod_left
  · simpa only [quad, H, integral_mul_const, integral_const_mul] using
      (integral_integral_swap (f := H) hi)

/-- Inverse Fourier representation of the Gaussian, with angular frequencies. -/
def spectral (t ω v : ℝ) : ℂ :=
  Complex.exp (Complex.I * v * ω) * (Real.exp (-t * ω ^ 2) : ℂ)

theorem spectral_integral (ht : 0 < t) (v : ℝ) :
    (∫ ω, spectral t ω v) = (((π/t) ^ (1/2:ℝ) : ℝ) : ℂ) * (D v t : ℂ) := by
  unfold spectral D
  rw [Complex.ofReal_cpow (by positivity : 0 ≤ π/t),
    show -(v^2/4/t) = -v^2/(4*t) by ring]
  push_cast
  exact fourierIntegral_gaussian (b := (t:ℂ)) (by simpa using ht) (v:ℂ)

theorem spectral_factor (ω y z : ℝ) :
    Complex.exp (Complex.I * ((y-z:ℝ):ℂ) * ω) = conj (wave ω y) * wave ω z := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

theorem quad_spectral (f : ℝ → ℂ) (t ω : ℝ) :
    quad f (spectral t ω) = ((Real.exp (-t * ω ^ 2) * ‖transform f ω‖ ^ 2 : ℝ) : ℂ) := by
  have hp (p : ℝ × ℝ) :
      conj (f p.1) * spectral t ω (p.1 - p.2) * f p.2 =
        (Real.exp (-t * ω ^ 2) : ℂ) *
          (conj (wave ω p.1 * f p.1) * (wave ω p.2 * f p.2)) := by
    rw [spectral, spectral_factor, map_mul]
    ring
  unfold quad
  simp_rw [hp]
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x => conj (wave ω x * f x)) (fun x => wave ω x * f x),
    integral_conj, ← transform, Complex.ofReal_mul, mul_comm (conj _), Complex.mul_conj,
    Complex.sq_norm]

theorem spectral_mix (hf : Integrable f) (hm : Measurable f) (ht : 0 < t) :
    Integrable (fun ω => Real.exp (-t * ω ^ 2) * ‖transform f ω‖ ^ 2) ∧
    (((π/t) ^ (1/2:ℝ) : ℝ) : ℂ) * quad f (fun v => (D v t : ℂ)) =
      ((∫ ω, Real.exp (-t * ω ^ 2) * ‖transform f ω‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hi, -, he⟩ := mix hf hm (spectral t)
    (by unfold Function.uncurry spectral; fun_prop)
    (fun ω => Real.exp (-t * ω ^ 2)) (integrable_exp_neg_mul_sq ht)
    (by
      filter_upwards with ω v
      rw [spectral, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp [Complex.norm_exp])
  simp_rw [quad_spectral] at hi he
  rw [integral_complex_ofReal] at he
  simp_rw [spectral_integral ht] at he
  rw [quad_scale f (fun v => (D v t : ℂ))] at he
  exact ⟨hi.re, he⟩

/-- Strict positivity as a complex identity, including vanishing imaginary part. -/
theorem gaussian_positive (hs : CompactAE f) (hm : MemLp f 2 volume)
    (hf : Measurable f) (hn : ¬ f =ᵐ[volume] 0) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ quad f (fun v => (D v t : ℂ)) = (r : ℂ) := by
  obtain ⟨ω, hω⟩ := exists_transform_ne hs hm hn
  obtain ⟨hi, he⟩ := spectral_mix (hs.integrable hm) hf ht
  have hc := continuous_transform (hs.integrable hm)
  have hp : 0 < ∫ ξ, Real.exp (-t * ξ ^ 2) * ‖transform f ξ‖ ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (x := ω)
      (by fun_prop) hi (fun ξ => (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
      (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hω)))
  have hd : 0 < (π/t) ^ (1/2:ℝ) := by positivity
  refine ⟨_, div_pos hp hd, ?_⟩
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hd.ne'), mul_comm]
  exact he

def gaussianEnergy (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  (quad f (fun v => (D v t : ℂ))).re

theorem gaussianEnergy_pos (hs : CompactAE f) (hm : MemLp f 2 volume)
    (hf : Measurable f) (hn : ¬ f =ᵐ[volume] 0) (ht : 0 < t) : 0 < gaussianEnergy f t := by
  obtain ⟨r, hr, he⟩ := gaussian_positive hs hm hf hn ht
  rwa [gaussianEnergy, he, Complex.ofReal_re]

def heatEnergy (α κ : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  t ^ (s α - 1) * F κ t * gaussianEnergy f t

theorem quad_density (hs : CompactAE f) (hm : MemLp f 2 volume)
    (hf : Measurable f) (hn : ¬ f =ᵐ[volume] 0) (ht : 0 < t) (α κ : ℝ) :
    quad f (fun v => (density α κ v t : ℂ)) = (heatEnergy α κ f t : ℂ) := by
  obtain ⟨r, _, he⟩ := gaussian_positive hs hm hf hn ht
  simp only [density, heatEnergy, gaussianEnergy, Complex.ofReal_mul]
  rw [quad_scale f (fun v => (D v t : ℂ)), he, Complex.ofReal_re]

def form (α κ : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ y, ∫ z, conj (f y) * (G α κ (y-z) : ℂ) * f z

/-- The weight at spatial separation zero dominates the full kernel.
The heat-integral representation is a real number, and its integrand
is integrable before cancellation of any frequencies. -/
theorem heat_mix (h1 : α < 1) (hk : 0 < κ) (hs : CompactAE f) (hm : MemLp f 2 volume)
    (hf : Measurable f) (hn : ¬ f =ᵐ[volume] 0) :
    IntegrableOn (heatEnergy α κ f) (Ioi 0) ∧
    Integrable (fun p : ℝ × ℝ => conj (f p.1) * (G α κ (p.1-p.2) : ℂ) * f p.2) ∧
    form α κ f = ((A α * ∫ t in Ioi 0, heatEnergy α κ f t : ℝ) : ℂ) := by
  obtain ⟨hi, hp, he⟩ := mix (hs.integrable hm) hf
    (fun t v => (density α κ v t : ℂ))
    (by unfold Function.uncurry density D F; fun_prop)
    (density α κ 0) (density_int h1 hk 0)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht v
      rw [Complex.norm_real, Real.norm_of_nonneg (density_pos ht _ _ _).le,
        density, density, D_zero]
      exact mul_le_mul_of_nonneg_left (D_le_one ht _)
        (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (F_pos _ _).le))
  have hq : (fun t => quad f (fun v => (density α κ v t : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (heatEnergy α κ f t : ℂ)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using
      quad_density hs hm hf hn ht α κ
  have hg (v : ℝ) : (G α κ v : ℂ) =
      (A α : ℂ) * ∫ t in Ioi 0, (density α κ v t : ℂ) := by
    rw [G_eq hk, Complex.ofReal_mul, integral_complex_ofReal]
  have hpair : Integrable (fun p : ℝ × ℝ => conj (f p.1) * (G α κ (p.1-p.2) : ℂ) * f p.2) := by
    refine (hp.const_mul (A α : ℂ)).congr ?_
    filter_upwards with p
    rw [hg]
    ring
  refine ⟨(hi.congr hq).re, hpair, ?_⟩
  rw [Measure.volume_eq_prod] at hpair
  have hform : form α κ f = quad f (fun v => (G α κ v : ℂ)) := by
    unfold quad
    rw [Measure.volume_eq_prod, integral_prod _ hpair]
    rfl
  rw [hform]
  simp_rw [hg]
  rw [quad_scale f (fun v => ∫ t in Ioi 0, (density α κ v t : ℂ)), he, integral_congr_ae hq,
    integral_complex_ofReal, Complex.ofReal_mul]

/-- Lemma (fr:kernels)(v) in terms of chosen measurable representatives.
The order on ℂ compares real parts and requires equal imaginary parts. -/
theorem kernels_v_fn (h1 : α < 1) (hk : 0 < κ) (hkk : κ < κ')
    (hs : CompactAE f) (hm : MemLp f 2 volume) (hf : Measurable f) (hn : ¬ f =ᵐ[volume] 0) :
    form α κ' f < form α κ f ∧ 0 < form α κ' f := by
  obtain ⟨hi, -, he⟩ := heat_mix h1 hk hs hm hf hn
  obtain ⟨hi', -, he'⟩ := heat_mix h1 (hk.trans hkk) hs hm hf hn
  rw [he, he', Complex.real_lt_real, Complex.zero_lt_real]
  constructor
  · apply mul_lt_mul_of_pos_left _ (A_pos h1)
    rw [← sub_pos, ← integral_sub hi hi']
    refine positive (hi.sub hi') ?_
    intro t ht
    exact sub_pos.mpr (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (F_strictAntiOn ht (mem_Ici.mpr hk.le)
        (mem_Ici.mpr (hk.trans hkk).le) hkk) (Real.rpow_pos_of_pos ht _))
      (gaussianEnergy_pos hs hm hf hn ht))
  · refine mul_pos (A_pos h1) (positive hi' ?_)
    intro t ht
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (F_pos _ _))
      (gaussianEnergy_pos hs hm hf hn ht)

/-- Lemma (fr:kernels)(v) for nonzero compactly supported L² classes.
The conclusion includes strict positivity and strict decrease with frequency. -/
theorem kernels_v (h1 : α < 1) (hk : 0 < κ) (hkk : κ < κ')
    (f : Lp ℂ 2 (volume : Measure ℝ)) (hs : CompactAE f) (hn : f ≠ 0) :
    (∫ y, ∫ z, conj (f y) * (G α κ' (y-z) : ℂ) * f z) <
      (∫ y, ∫ z, conj (f y) * (G α κ (y-z) : ℂ) * f z) ∧
    0 < (∫ y, ∫ z, conj (f y) * (G α κ' (y-z) : ℂ) * f z) :=
  kernels_v_fn h1 hk hkk hs (Lp.memLp f) (Lp.stronglyMeasurable f).measurable
    (mt Lp.eq_zero_iff_ae_eq_zero.mpr hn)

end Gsqg.FrozenPositive
