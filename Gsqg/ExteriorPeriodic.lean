module

public import Gsqg.FrozenVertical
public import Gsqg.ExteriorImageKernel
public import Gsqg.ExteriorZero
public import Gsqg.HeatPotentialBound
public import Gsqg.Quotient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Fourier.PoissonSummation

@[expose] public section

/-!
# The vertical Fourier series of the first-strip kernel

Proposition 5.13, Step 3. For nonzero horizontal frequency the vertical
transform is integrable. Rescaling to a unit circle before Poisson
summation separates the angular frequency 2πm/P from the factor 1/P.
-/

noncomputable section
open Set Real MeasureTheory Filter Asymptotics
open scoped FourierTransform
namespace Gsqg.ExteriorPeriodic

open FrozenKernel FrozenPositive

variable {α κ P ξ : ℝ}

/-- A moment in heat time gives quadratic decay in space. -/
lemma tail (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    v^2 * G α κ v ≤ 4 * A α * ((κ^2)^(-(s α+1)) * Gamma (s α+1)) := by
  obtain ⟨hi,he⟩ := HeatKernel.laplace (show 0 < s α+1 by linarith [s_pos h1]) (sq_pos_of_pos hk)
  rw [G_eq hk, ← he]
  have hb : v^2 * (∫ t in Ioi 0, density α κ v t) ≤
      4 * ∫ t : ℝ in Ioi 0, t^((s α+1)-1)*exp (-(κ^2*t)) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae ((density_int h1 hk v).const_mul _) (hi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have h : v^2 * D v t ≤ 4*t := by
      rw [D, exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      have hu : v^2/4/t ≤ exp (v^2/4/t) := by linarith [Real.add_one_le_exp (v^2/4/t)]
      rw [div_le_iff₀ ht] at hu
      linarith
    rw [density,F,show s α+1-1 = (s α-1)+1 by ring,Real.rpow_add_one ht.ne']
    nlinarith only [mul_le_mul_of_nonneg_left h
      (show 0 ≤ t^(s α-1)*exp (-(κ^2*t)) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (A_pos h1).le]


def scaled (α κ P x : ℝ) : ℂ := G α κ (P*x)

theorem scaled_decay (h1 : α < 1) (hk : 0 < κ) (hP : 0 < P) :
    scaled α κ P =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2:ℝ)) := by
  refine isBigO_iff.mpr ⟨4 * A α * ((κ^2)^(-(s α+1)) * Gamma (s α+1)) / P^2,?_⟩
  filter_upwards [(isCompact_singleton (x := (0:ℝ))).compl_mem_cocompact] with x hx
  have hn : x ≠ 0 := hx
  rw [scaled,Complex.norm_real,Real.norm_of_nonneg (G_pos h1 hk _).le,
    Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg x),Real.rpow_two,sq_abs,
    ← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity)]
  rw [← mul_pow, mul_comm]
  exact tail h1 hk _

theorem transform_scaled (h1 : α < 1) (hk : 0 < κ) (hP : 0 < P) (w : ℝ) :
    𝓕 (scaled α κ P) w = ((P⁻¹ * (κ^2+(2*π/P*w)^2)^(-1+α/2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Complex.ofReal_mul,
    ← FrozenVertical.transform_G h1 hk (2*π/P*w),transform]
  have he := Measure.integral_comp_mul_left
    (fun x => wave (2*π/P*w) x * (G α κ x : ℂ)) P
  rw [abs_of_pos (inv_pos.mpr hP),Complex.real_smul] at he
  rw [← he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [scaled,wave,smul_eq_mul]
  congr 2
  push_cast
  field_simp

def multiplier (α κ P w : ℝ) := (κ^2 + (2*π/P*w)^2)^(-1+α/2)

lemma multiplier_decay (h1 : α < 1) (hP : 0 < P) (κ : ℝ) :
    multiplier α κ P =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2-α)) := by
  refine isBigO_iff.mpr ⟨(2*π/P)^(-(2-α)),?_⟩
  filter_upwards [(isCompact_singleton (x := (0:ℝ))).compl_mem_cocompact] with x hx
  have hn : x ≠ 0 := hx
  have hs : 0 < 2*π/P := by positivity
  rw [multiplier,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ← Real.mul_rpow hs.le (abs_nonneg x),
    show 2*π/P*|x| = |2*π/P*x| by rw [abs_mul,abs_of_pos hs],
    show -(2-α) = (2:ℕ)*(-1+α/2) by push_cast; ring,
    Real.rpow_natCast_mul (abs_nonneg _),sq_abs]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
    (by linarith)

theorem summable_multiplier (h1 : α < 1) (hP : 0 < P) (κ : ℝ) :
    Summable fun n : ℤ => multiplier α κ P n :=
  summable_of_isBigO (Real.summable_abs_int_rpow (show 1 < 2-α by linarith))
    ((multiplier_decay h1 hP κ).comp_tendsto Int.tendsto_coe_cofinite)


def vertical (α ξ P v : ℝ) (n : ℤ) : ℂ :=
  (multiplier α ξ P n : ℂ) * Complex.exp (((2*π/P*n*v : ℝ) : ℂ) * Complex.I)

lemma vertical_norm (α ξ P v : ℝ) (n : ℤ) :
    ‖vertical α ξ P v n‖ = multiplier α ξ P n := by
  rw [vertical,norm_mul,Complex.norm_real,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,
    sub_zero, exp_zero,mul_one]
  exact Real.norm_of_nonneg (by unfold multiplier; positivity)

theorem vertical_summable (h1 : α < 1) (hP : 0 < P) (ξ v : ℝ) :
    Summable (vertical α ξ P v) :=
  (summable_multiplier h1 hP ξ).of_norm_bounded fun n => (vertical_norm α ξ P v n).le

theorem poisson (ha : 0 < α) (h1 : α < 1) (hP : 0 < P) (hk : ξ ≠ 0) (v : ℝ) :
    ((∑' n : ℤ, G α |ξ| (v + ExteriorImages.shift P n) : ℝ) : ℂ) =
      (P⁻¹:ℝ) * ∑' n, vertical α ξ P v n := by
  have hp := abs_pos.mpr hk
  have hc : Continuous (scaled α |ξ| P) :=
    (G_continuous ha h1 hp.le |>.comp (continuous_const.mul continuous_id)).ofReal
  have ht (n : ℤ) : 𝓕 (scaled α |ξ| P) n = (P⁻¹:ℝ) * (multiplier α ξ P n : ℂ) := by
    rw [transform_scaled h1 hp hP,sq_abs,Complex.ofReal_mul]
    rfl
  have hs : Summable fun n : ℤ => 𝓕 (scaled α |ξ| P) n := by
    simp_rw [ht]
    exact (Complex.ofRealCLM.summable (summable_multiplier h1 hP ξ)).mul_left _
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two
    (scaled_decay h1 hp hP) hs (v/P)
  rw [Complex.ofReal_tsum,← tsum_mul_left]
  refine Eq.trans ?_ (he.trans ?_)
  · apply tsum_congr
    intro n
    rw [scaled,mul_add,mul_div_cancel₀ _ hP.ne']
    rfl
  · apply tsum_congr
    intro n
    rw [ht,AddCircle.fourier_coe_apply,vertical,mul_assoc]
    congr 3
    push_cast
    ring


section Scalar

open HeatPotential

/-- Horizontal transform on a period 2π of the normalized torus potential. -/
def slice (α : ℝ) (m : ℤ) (y : ℝ) : ℂ :=
  ∫ x in Icc (-π) π, wave m x * (potential α (x,y) : ℂ)

theorem slice_periodic (α : ℝ) (m : ℤ) : Function.Periodic (slice α m) (2*π) := by
  intro y
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have h := potential_periodic α (x,y) (0,1)
  simp only [lattice,Int.cast_zero,Int.cast_one,mul_zero,mul_one,Prod.mk_add_mk,add_zero] at h
  dsimp only
  rw [h]

lemma majorant_integrable (h1 : α < 1) :
    IntegrableOn (fun x : ℝ => |x| ^ (-α)) (Icc (-π) π) := by
  have hp : IntervalIntegrable (fun x : ℝ => |x| ^ (-α)) volume 0 π := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π)
      (show -1 < -α by linarith)
    rw [intervalIntegrable_iff, uIoc_of_le pi_pos.le] at h ⊢
    exact h.congr_fun (fun x hx => by rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hn : IntervalIntegrable (fun x : ℝ => |x| ^ (-α)) volume (-π) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [abs_neg,neg_neg,neg_zero] using hp.symm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self pi_pos.le)).mp
    (hn.trans hp)

lemma measurable_potential (ha : 0 < α) (h1 : α < 1) : Measurable (potential α) := by
  have hm : Measurable (fun p : ℝ × Point => integrand α p.1 p.2) := by
    have hs : Measurable (Function.uncurry HeatKernel.torusHeat) := by
      unfold Function.uncurry HeatKernel.torusHeat
      exact Measurable.tsum (fun j => show Measurable
        (fun p : ℝ × Point => HeatKernel.heat p.1 (p.2 + lattice j)) by
          unfold HeatKernel.heat Kernel.radius
          fun_prop)
    exact (measurable_fst.pow_const _).mul (hs.sub measurable_const)
  have hs : Measurable (short α) :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0:ℝ) 1))).measurable
  exact measurable_const.mul (hs.add (long_smooth ha h1).1.continuous.measurable)

lemma slice_continuity (ha : 0 < α) (h1 : α < 1) (m : ℤ) {C : ℝ}
    (hb : ∀ z ∈ cell, z.1 ≠ 0 → ContinuousWithinAt (potential α) cell z ∧
      ‖potential α z‖ ≤ C * (1 + |z.1| ^ (-α))) :
    ContinuousOn (slice α m) (Icc (-π) π) := by
  let M := volume.restrict (Icc (-π) π)
  have hi : Integrable (fun x : ℝ => C*(1+|x|^(-α))) M :=
    ((integrableOn_const (s := Icc (-π) π) isCompact_Icc.measure_lt_top.ne).add
      (majorant_integrable h1)).const_mul C
  unfold slice
  refine continuousOn_of_dominated (bound := fun x : ℝ => C*(1+|x|^(-α))) ?_ ?_ hi ?_
  · intro y _
    have hm := measurable_potential ha h1
    exact (show Measurable (fun x : ℝ => wave m x * (potential α (x,y) : ℂ)) by
      unfold wave
      fun_prop).aestronglyMeasurable
  · intro y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne M 0] with x hx hn
    rw [norm_mul,norm_wave,one_mul,Complex.norm_real]
    exact (hb (x,y) ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩ hn).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc, Measure.ae_ne M 0] with x hx hn
    have hc : ContinuousOn (fun y => potential α (x,y)) (Icc (-π) π) := by
      intro y hy
      exact (hb (x,y) ⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩ hn).1.comp
        (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun t ht => ⟨⟨hx.1,ht.1⟩,⟨hx.2,ht.2⟩⟩)
    exact continuousOn_const.mul hc.ofReal

theorem slice_transform (ha : 0 < α) (h1 : α < 1) (m n : ℤ) :
    (∫ y in Icc (-π) π, wave n y * slice α m y) = (symbol α (m,n) : ℂ) := by
  let f := fun z : Point => (potential α z : ℂ) * Shift.phase (m,n) z
  have hi : IntegrableOn f cell := by
    have h := potential_integrable ha h1
    refine h.norm.mono' (h.ofReal.aestronglyMeasurable.mul
      (Shift.continuous_phase _).aestronglyMeasurable) (.of_forall fun z => ?_)
    simp [f,HeatKernel.phase_norm]
  have he : (∫ z in cell, f z) = _ := potential_transform ha h1 (m,n)
  rw [IntegrableOn] at hi
  rw [cell,Icc_prod_eq,Measure.volume_eq_prod,← Measure.prod_restrict] at hi he
  rw [← he,integral_prod_symm _ hi]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only
  rw [slice,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [f,wave,Shift.phase,Complex.ofReal_add,Complex.ofReal_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  ring_nf


local instance period_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

def circle (α : ℝ) (m : ℤ) := AddCircle.liftIco (2*π) (-π) (slice α m)

lemma circle_value (α : ℝ) (m : ℤ) (y : ℝ) :
    circle α m (y : AddCircle (2*π)) = slice α m y :=
  AddCircle.liftIco_coe_apply_of_periodic (slice_periodic α m) _ _

lemma circle_fourier (n : ℤ) (y : ℝ) :
    AddCircle.fourier n (y : AddCircle (2*π)) =
      Complex.exp (((n*y : ℝ) : ℂ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

lemma slice_fourier (ha : 0 < α) (h1 : α < 1) (m n : ℤ) :
    AddCircle.fourierCoeff (circle α m) n =
      (((2*π)⁻¹ * symbol α (m,n) : ℝ) : ℂ) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-π), show -π+2*π = π by ring,
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le),← integral_Icc_eq_integral_Ioc,
    one_div,Complex.real_smul,Complex.ofReal_mul,← slice_transform ha h1]
  apply congrArg (fun q : ℂ => (((2*π)⁻¹:ℝ):ℂ) * q)
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only
  rw [circle_fourier,circle_value,smul_eq_mul,wave]
  congr 2
  push_cast
  ring

lemma summable_symbol (h1 : α < 1) (m : ℤ) :
    Summable fun n : ℤ => symbol α (m,n) := by
  apply (summable_multiplier h1 (by positivity : 0 < 2*π) m).of_norm_bounded
  intro n
  simp only [symbol,multiplier,div_self (by positivity : 2*π ≠ 0),one_mul]
  split
  · rw [norm_zero]
    positivity
  · exact (Real.norm_of_nonneg (by positivity)).le

theorem slice_series (ha : 0 < α) (h1 : α < 1) (m : ℤ)
    (hc : ContinuousOn (slice α m) (Icc (-π) π)) (y : ℝ) :
    slice α m y = (((2*π)⁻¹ : ℝ) : ℂ) *
      ∑' n : ℤ, (symbol α (m,n) : ℂ) * Complex.exp (((n*y:ℝ):ℂ)*Complex.I) := by
  have h : Continuous (circle α m) := AddCircle.liftIco_continuous
    ((slice_periodic α m) (-π)).symm (by rwa [show -π+2*π = π by ring])
  let f : C(AddCircle (2*π), ℂ) := ⟨_,h⟩
  have hs : Summable (AddCircle.fourierCoeff f) := by
    change Summable (AddCircle.fourierCoeff (circle α m))
    rw [show AddCircle.fourierCoeff (circle α m) =
      (fun n => (((2*π)⁻¹ * symbol α (m,n) : ℝ) : ℂ)) from funext (slice_fourier ha h1 m)]
    exact Complex.ofRealCLM.summable ((summable_symbol h1 m).mul_left _)
  have he := (AddCircle.hasSum_fourier_series_apply_of_summable hs (y : AddCircle (2*π))).tsum_eq
  change (∑' n, AddCircle.fourierCoeff (circle α m) n •
      AddCircle.fourier n (y : AddCircle (2*π))) = circle α m (y : AddCircle (2*π)) at he
  rw [circle_value] at he
  rw [← he,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [slice_fourier ha h1,circle_fourier,Complex.ofReal_mul,smul_eq_mul,mul_assoc]


/-- The exact rescaling of the mean-free Green function in Step 1. -/
def green (α P x y : ℝ) := (2*π/P)^α * potential α (2*π/P*x,2*π/P*y)

def horizontal (α P : ℝ) (m : ℤ) (v : ℝ) :=
  ∫ x in Icc (-P/2) (P/2), wave (2*π/P*m) x * (green α P x v : ℂ)

theorem rescale (hP : 0 < P) (α : ℝ) (m : ℤ) (v : ℝ) :
    horizontal α P m v =
      (((2*π/P)^α * (2*π/P)⁻¹:ℝ):ℂ) * slice α m (2*π/P*v) := by
  let d := 2*π/P
  have hd : 0 < d := by unfold d; positivity
  have h := intervalIntegral.integral_comp_mul_left
    (a := -P/2) (b := P/2)
    (fun x => wave m x * (potential α (x,d*v) : ℂ)) hd.ne'
  have h₀ : d*(-P/2) = -π := by unfold d; field_simp
  have h₁ : d*(P/2) = π := by unfold d; field_simp
  rw [h₀,h₁,intervalIntegral.integral_of_le (by linarith : -P/2 ≤ P/2),
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,Complex.real_smul] at h
  change _ = (((d^α * d⁻¹:ℝ):ℂ) * ∫ x in Icc (-π) π,
    wave m x * (potential α (x,d*v) : ℂ))
  rw [horizontal,Complex.ofReal_mul,mul_assoc,← h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have hw : wave (d*m) x = wave m (d*x) := by
    unfold wave
    congr 1
    push_cast
    ring
  dsimp only
  rw [green,Complex.ofReal_mul,hw]
  exact mul_left_comm _ _ _

theorem harmonic_scale_pair (hP : 0 < P) {m n : ℤ} (hm' : (m,n) ≠ (0:Mode))
    (α v : ℝ) :
    (((2*π/P)^α * (2*π/P)⁻¹:ℝ):ℂ) * (((2*π)⁻¹:ℝ):ℂ) *
      ((symbol α (m,n) : ℂ) * Complex.exp (((n*(2*π/P*v):ℝ):ℂ)*Complex.I)) =
    (P⁻¹:ℝ) * vertical α (2*π/P*m) P v n := by
  let d := 2*π/P
  have hd : 0 < d := by unfold d; positivity
  have hs : multiplier α (d*m) P n = d^(α-2) * symbol α (m,n) := by
    rw [multiplier,symbol,ite_eq_right hm']
    change ((d*m)^2+(d*n)^2)^(-1+α/2) = _
    rw [mul_pow,mul_pow,← mul_add,Real.mul_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul hd.le,Nat.cast_ofNat,show 2*(-1+α/2) = α-2 by ring]
  have hc : d^α * d⁻¹ * (2*π)⁻¹ = P⁻¹ * d^(α-2) := by
    rw [Real.rpow_sub hd, Real.rpow_two]
    unfold d
    field_simp
  have hh := congrArg Complex.ofReal hc
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul] at hh
  rw [show (n:ℝ)*(2*π/P*v) = 2*π/P*n*v by ring,vertical,hs,Complex.ofReal_mul,hh,
    Complex.ofReal_mul (d^(α-2)) (symbol α (m,n))]
  ring

theorem horizontal_series (ha : 0 < α) (h1 : α < 1) (hP : 0 < P) {m : ℤ} (hm : m ≠ 0)
    (hc : ContinuousOn (slice α m) (Icc (-π) π)) (v : ℝ) :
    horizontal α P m v = (P⁻¹:ℝ) * ∑' n, vertical α (2*π/P*m) P v n := by
  rw [rescale hP,slice_series ha h1 m hc,← mul_assoc,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro n
  exact harmonic_scale_pair hP (show (m,n) ≠ (0:Mode) by
    intro h
    exact hm (congrArg Prod.fst h)) α v


end Scalar

section Convolution

open HeatPotential ExteriorGaussian

variable {Y : ℝ} {m : ℤ}

theorem wave_periodic (hP : 0 < P) (m : ℤ) :
    Function.Periodic (wave (2*π/P*m)) P := by
  intro x
  rw [wave,wave]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-m,?_⟩
  push_cast
  field_simp
  ring

lemma green_periodic (hP : 0 < P) (α v : ℝ) : Function.Periodic (fun x => green α P x v) P := by
  intro x
  have he := potential_periodic α (2*π/P*x,2*π/P*v) (1,0)
  simp only [lattice,Int.cast_zero,Int.cast_one,mul_zero,mul_one,Prod.mk_add_mk,add_zero] at he
  dsimp only [green]
  rw [mul_add,div_mul_cancel₀ _ hP.ne',he]

lemma translate_period {f : ℝ → ℂ} (hP : 0 < P) (hf : Function.Periodic f P) (x : ℝ) :
    (∫ r in Icc (-P/2) (P/2), f (r-x)) = ∫ r in Icc (-P/2) (P/2), f r := by
  have hu := hf.intervalIntegral_add_eq (-P/2-x) (-P/2)
  rw [show -P/2-x+P = P/2-x by ring,show -P/2+P = P/2 by ring] at hu
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -P/2 ≤ P/2),
    ← intervalIntegral.integral_of_le (by linarith : -P/2 ≤ P/2),
    intervalIntegral.integral_comp_sub_right,hu]

theorem translate_green (hP : 0 < P) (α : ℝ) (m : ℤ) (v x : ℝ) :
    (∫ r in Icc (-P/2) (P/2), wave (2*π/P*m) r * (green α P (r-x) v : ℂ)) =
      wave (2*π/P*m) x * horizontal α P m v := by
  let f := fun r => wave (2*π/P*m) r * (green α P r v : ℂ)
  have hp : Function.Periodic f P := by
    intro r
    unfold f
    have he := green_periodic hP α v r
    dsimp only at he
    rw [wave_periodic hP m r,he]
  change _ = _ * ∫ r in Icc (-P/2) (P/2), f r
  rw [← translate_period hP hp x, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  dsimp only [f,wave]
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma green_vertical_bound (hP : 16 ≤ P) (hz : (Y:ℂ) ∈ region) {C : ℝ}
    (hb : ∀ z ∈ cell, z ≠ 0 → ‖potential α z‖ ≤ C*(1+Kernel.radius z ^ (-α)))
    (hc : 0 < C) (ha : 0 < α) (x : ℝ) {p : Point} (hp : p ∈ slab) :
    ‖green α P x (Y-p.2)‖ ≤
      (2*π/P)^α * (C * (1 + (2*π/P*(|Y|-1/8)) ^ (-α))) := by
  have hP' : 0 < P := by linarith
  let d := 2*π/P
  have hd : 0 < d := by unfold d; positivity
  have hy : 1/8 < |Y| := hz.1
  have hy' : |Y| < 15/8 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hz.2.2
  change |p.2| ≤ 1/8 at hp
  have hv : d*(|Y|-1/8) ≤ |d*(Y-p.2)| := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_sub_left hp _).trans (abs_sub_abs_le_abs_sub _ _)) hd.le
  have hv' : |d*(Y-p.2)| ≤ π := by
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left
      (show |Y-p.2| ≤ 2 by linarith [abs_sub Y p.2]) hd.le).trans ?_
    rw [show d = 2*π/P from rfl,div_mul_eq_mul_div,div_le_iff₀ hP']
    nlinarith [pi_pos]
  obtain ⟨w,hw,k,hk⟩ := Gsqg.Quotient.exists_cell (d*x,0)
  let z : Point := (w.1,d*(Y-p.2))
  have hcell : z ∈ cell := ⟨⟨hw.1.1,(abs_le.mp hv').1⟩,⟨hw.2.1,(abs_le.mp hv').2⟩⟩
  have he : (d*x,d*(Y-p.2)) = z + lattice (k.1,0) := by
    apply Prod.ext
    · have hf := congrArg Prod.fst hk
      exact hf
    · simp [z,lattice]
  have hl : 0 < d*(|Y|-1/8) := mul_pos hd (sub_pos.mpr hy)
  have hne : z ≠ 0 := fun e => abs_pos.mp (hl.trans_le hv) (congrArg Prod.snd e)
  have hr : d*(|Y|-1/8) ≤ Kernel.radius z := hv.trans
    ((show |d*(Y-p.2)| ≤ ‖z‖ from by rw [Prod.norm_def]; exact le_max_right _ _).trans
      (Kernel.norm_le_radius z))
  rw [green,he,potential_periodic α z (k.1,0),norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2*π/P)^α)]
  exact mul_le_mul_of_nonneg_left ((hb z hcell hne).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos hl hr
      (neg_nonpos.mpr ha.le))) hc.le)) (by positivity)


/-- The external stream function in physical coordinates. An admissible
source is supported in the thin slab within one horizontal cell. The
identity below holds for arbitrary integrable data restricted to the slab. -/
def stream (α P : ℝ) (q : Source) (X Y : ℝ) :=
  (2*π/P)^(-α) * ∫ p in slab, green α P (X-p.1) (Y-p.2) * q p

def average (α P : ℝ) (q : Source) (m : ℤ) (Y : ℝ) :=
  (P⁻¹:ℝ) * ∫ r in Icc (-P/2) (P/2), wave (2*π/P*m) r * (stream α P q r Y : ℂ)

def joint (α P : ℝ) (q : Source) (m : ℤ) (Y r : ℝ) (p : Point) :=
  wave (2*π/P*m) r * (green α P (r-p.1) (Y-p.2) : ℂ) * (q p : ℂ)

theorem joint_integrable (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) {C : ℝ}
    (hb : ∀ z ∈ cell, z ≠ 0 → ‖potential α z‖ ≤ C*(1+Kernel.radius z ^ (-α)))
    (hc : 0 < C) (q : Source) (m : ℤ) :
    Integrable (Function.uncurry (joint α P q m Y))
      ((volume.restrict (Icc (-P/2) (P/2))).prod (volume.restrict slab)) := by
  let M := (2*π/P)^α * (C * (1 + (2*π/P*(|Y|-1/8)) ^ (-α)))
  have hi : IntegrableOn (fun _ : ℝ => M) (Icc (-P/2) (P/2)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hq := (memLp_one_iff_integrable.mp (Lp.memLp q)).norm.integrableOn (s := slab)
  refine (hi.mul_prod hq).mono' ?_ ?_
  · have hm := measurable_potential ha h1
    have hq' := (Lp.stronglyMeasurable q).measurable
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry joint wave green
    fun_prop
  · have hp : ∀ᵐ w ∂(volume.restrict (Icc (-P/2) (P/2))).prod (volume.restrict slab),
        w.2 ∈ slab := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurable_slab)
    filter_upwards [hp] with w hw
    simp only [Function.uncurry,joint,norm_mul,norm_wave,one_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (green_vertical_bound hP hz hb hc ha _ hw)
      (norm_nonneg _)

theorem raw_average (hP : 0 < P) (q : Source) (m : ℤ)
    (hi : Integrable (Function.uncurry (joint α P q m Y))
      ((volume.restrict (Icc (-P/2) (P/2))).prod (volume.restrict slab))) :
    average α P q m Y = (((2*π/P)^(-α)/P : ℝ) : ℂ) *
      ∫ p in slab, horizontal α P m (Y-p.2) * ExteriorImageKernel.source (2*π/P*m) q p := by
  let d := 2*π/P
  have he (r : ℝ) : wave (d*m) r * (stream α P q r Y : ℂ) =
      (d^(-α):ℝ) * ∫ p in slab, joint α P q m Y r p := by
    rw [stream,Complex.ofReal_mul,← integral_complex_ofReal,mul_left_comm]
    apply congrArg (fun z : ℂ => ((d^(-α):ℝ):ℂ) * z)
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurable_slab
    intro p _
    simp only [joint,Complex.ofReal_mul,mul_assoc,d]
  have hj (p : Point) :
      (∫ r in Icc (-P/2) (P/2), joint α P q m Y r p) =
      horizontal α P m (Y-p.2) * ExteriorImageKernel.source (d*m) q p := by
    have hw : Complex.exp (-((d*m*p.1 : ℝ) : ℂ) * Complex.I) = wave (d*m) p.1 := by
      rw [wave]
      congr 1
      push_cast
      ring
    unfold joint
    rw [integral_mul_const,translate_green hP,ExteriorImageKernel.source,hw]
    unfold d
    ring
  unfold d at he hj
  rw [average]
  simp_rw [he]
  rw [integral_const_mul,integral_integral_swap hi]
  simp_rw [hj]
  rw [← mul_assoc,← Complex.ofReal_mul,mul_comm P⁻¹,← div_eq_mul_inv]


theorem grid_spacing (hP : 0 < P) (hm : m ≠ 0) : 1 ≤ |2*π/P * m| * P := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π/P)]
  calc
    1 ≤ 2*π * |(m:ℝ)| := one_le_mul_of_one_le_of_one_le (by linarith [Real.one_le_pi_div_two])
      (by exact_mod_cast Int.one_le_abs hm)
    _ = _ := by field_simp

theorem identify_aux (ha : 0 < α) (h1 : α < 1) (hP : 0 < P)
    (hm : m ≠ 0) (hc : ContinuousOn (slice α m) (Icc (-π) π)) (v : ℝ) :
    horizontal α P m v = (ExteriorImageKernel.periodized α (2*π/P*m) P v : ℂ) := by
  rw [horizontal_series ha h1 hP hm hc]
  exact (poisson ha h1 hP (ExteriorImages.xi_ne (grid_spacing hP hm)) v).symm

theorem coefficient_aux (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hm : m ≠ 0) (hz : (Y:ℂ) ∈ region) (q : Source)
    (hc : ContinuousOn (slice α m) (Icc (-π) π))
    (hi : Integrable (Function.uncurry (joint α P q m Y))
      ((volume.restrict (Icc (-P/2) (P/2))).prod (volume.restrict slab))) :
    average α P q m Y = ExteriorImages.coefficient α (2*π/P) P (2*π/P*m) q Y := by
  have hP' : 0 < P := by linarith
  rw [raw_average hP' q m hi,ExteriorImageKernel.coefficient_real ha h1 hP
    (grid_spacing hP' hm) hz]
  simp_rw [identify_aux ha h1 hP' hm hc]


/-- Projection of the actual scalar Green function equals the analytic
series of images everywhere on the real axis, including the vertical seam. -/
theorem horizontal_eq (ha : 0 < α) (h1 : α < 1) (hP : 0 < P)
    (hm : m ≠ 0) (v : ℝ) :
    horizontal α P m v = (P⁻¹:ℝ) * (∑' n, vertical α (2*π/P*m) P v n) ∧
    horizontal α P m v = (ExteriorImageKernel.periodized α (2*π/P*m) P v : ℂ) := by
  obtain ⟨_,_,h⟩ := HeatPotentialBound.regular ha h1
  have hc := slice_continuity ha h1 m h
  exact ⟨horizontal_series ha h1 hP hm hc v,identify_aux ha h1 hP hm hc v⟩

/-- The coefficient of the physical convolution is the real trace of
the holomorphic function estimated in ExteriorImages. -/
theorem coefficient_eq (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hm : m ≠ 0) (hz : (Y:ℂ) ∈ region) (q : Source) :
    average α P q m Y = ExteriorImages.coefficient α (2*π/P) P (2*π/P*m) q Y := by
  obtain ⟨_,_,h⟩ := HeatPotentialBound.regular ha h1
  obtain ⟨_,hc,hb⟩ := HeatPotentialBound.cell_regular ha h1
  exact coefficient_aux ha h1 hP hm hz q (slice_continuity ha h1 m h)
    (joint_integrable ha h1 hP hz (fun z h₁ h₂ => (hb z h₁ h₂).2) hc q m)

/-- Specialization to the harmonic grid of the first strip. -/
theorem grid_coefficient (ha : 0 < α) (h1 : α < 1) {f : ℝ} {N : ℕ}
    (hP : 16 ≤ ExteriorImages.period f N) (hm : m ≠ 0) (hz : (Y:ℂ) ∈ region) (q : Source) :
    average α (ExteriorImages.period f N) q m Y =
      ExteriorImages.coefficient α (f/N) (ExteriorImages.period f N) (f*((m:ℝ)/N)) q Y := by
  have he : 2*π / ExteriorImages.period f N = f/N := by
    rw [ExteriorImages.period,div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)]
  rw [coefficient_eq ha h1 hP hm hz,he,show f/N*m = f*((m:ℝ)/N) by ring]


/-- On the horizontal mean only the simultaneous zero pair is omitted. -/
lemma zero_scale (hP : 0 < P) (α v : ℝ) (n : ℤ) :
    (((2*π/P)^α * (2*π/P)⁻¹:ℝ):ℂ) * (((2*π)⁻¹:ℝ):ℂ) *
      ((symbol α (0,n) : ℂ) * Complex.exp (((n*(2*π/P*v):ℝ):ℂ)*Complex.I)) =
    (P⁻¹:ℝ) * ExteriorZero.vertical α (2*π/P) v n := by
  by_cases hn : n = 0
  · subst n
    simp [symbol,ExteriorZero.vertical,show ((0,0):Mode) = 0 from rfl]
  have hp : ((0,n):Mode) ≠ 0 := by intro e; exact hn (congrArg Prod.snd e)
  have he : vertical α (2*π/P*(↑(0:ℤ):ℝ)) P v n = ExteriorZero.vertical α (2*π/P) v n := by
    rw [vertical,ExteriorZero.vertical,ite_eq_right hn,Int.cast_zero,mul_zero,multiplier,
      zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,
      show -(2-α) = (2:ℕ)*(-1+α/2) by push_cast; ring,
      Real.rpow_natCast_mul (abs_nonneg _),sq_abs]
  rw [← he]
  exact harmonic_scale_pair hP hp α v

theorem horizontal_zero (ha : 0 < α) (h1 : α < 1) (hP : 0 < P) (v : ℝ) :
    horizontal α P 0 v = (P⁻¹:ℝ) * ∑' n, ExteriorZero.vertical α (2*π/P) v n := by
  obtain ⟨_,_,h⟩ := HeatPotentialBound.regular ha h1
  rw [rescale hP,slice_series ha h1 0 (slice_continuity ha h1 0 h),← mul_assoc,
    ← tsum_mul_left,← tsum_mul_left]
  exact tsum_congr (zero_scale hP α v)

theorem average_zero (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) (q : Source) :
    average α P q 0 Y = ExteriorZero.coefficient α (2*π/P) P q Y := by
  obtain ⟨_,hc,hb⟩ := HeatPotentialBound.cell_regular ha h1
  have hp : 0 < P := by linarith
  have hi := joint_integrable ha h1 hP hz (fun z h₁ h₂ => (hb z h₁ h₂).2) hc q 0
  have he := ExteriorZero.coefficient_real h1 (by positivity : 0 < 2*π/P) q Y
  dsimp only at he
  rw [show 2*π/(2*π/P) = P by rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)]] at he
  rw [raw_average hp q 0 hi,he]
  apply congrArg (fun z : ℂ => ((((2*π/P)^(-α)/P : ℝ) : ℂ)) * z)
  apply setIntegral_congr_fun measurable_slab
  intro p _
  simp only [horizontal_zero ha h1 hp,ExteriorImageKernel.source,Int.cast_zero,
    mul_zero,zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,mul_one,Complex.real_smul]
  exact mul_comm _ _

/-- Simultaneous identification of every harmonic of the stream function.
The horizontal mean is included before composition with the graph. -/
theorem all_modes (ha : 0 < α) (h1 : α < 1) {f : ℝ} {N : ℕ}
    (hf : 0 < f) (hN : 0 < N) (hP : 16 ≤ ExteriorImages.period f N)
    (hz : (Y:ℂ) ∈ region) (q : Source) (m : ℤ) :
    average α (ExteriorImages.period f N) q m Y =
      ExteriorZero.frequency α f N q (f*((m:ℝ)/N)) Y := by
  by_cases hm : m = 0
  · subst m
    have he : 2*π / ExteriorImages.period f N = f/N := by
      rw [ExteriorImages.period,div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)]
    rw [average_zero ha h1 hP hz,he]
    simp [ExteriorZero.frequency]
  · have hξ : f*((m:ℝ)/N) ≠ 0 := mul_ne_zero hf.ne'
      (div_ne_zero (Int.cast_ne_zero.mpr hm) (by positivity))
    rw [grid_coefficient ha h1 hP hm hz,ExteriorZero.frequency,ite_eq_right hξ]

/-- For a source given on the central period cell and extended by zero,
restriction to the thin slab computes precisely the one-cell convolution. -/
theorem stream_cell (α X Y : ℝ) (q : Source) {γ : ℝ} (hP : 16 ≤ P) (hg : γ ≤ 1/16)
    (hs : ∀ᵐ p ∂volume, q p ≠ 0 → |p.1| ≤ P/2 ∧ |p.2| ≤ 2*γ) :
    stream α P q X Y =
      (2*π/P)^(-α) * ∫ p in Icc (-P/2,-P/2) (P/2,P/2),
        green α P (X-p.1) (Y-p.2) * q p := by
  unfold stream
  apply congrArg (fun v : ℝ => (2*π/P)^(-α) * v)
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).trans
    (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  · filter_upwards [hs] with p hp
    intro h
    have he : q p = 0 := by
      by_contra hn
      apply h
      change |p.2| ≤ 1/8
      linarith [(hp hn).2]
    simp [he]
  · filter_upwards [hs] with p hp
    intro h
    have he : q p = 0 := by
      by_contra hn
      apply h
      have h₁ := abs_le.mp (hp hn).1
      have h₂ := abs_le.mp (hp hn).2
      change (-P/2 ≤ p.1 ∧ -P/2 ≤ p.2) ∧ p.1 ≤ P/2 ∧ p.2 ≤ P/2
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    simp [he]

end Convolution

end Gsqg.ExteriorPeriodic
