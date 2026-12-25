module

public import Gsqg.ExteriorImages
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# The horizontal zero mode for the first strip

Step 3 of Proposition 5.13. A Laplace parameter sums the positive
vertical Fourier modes as a geometric series. Reflection supplies
the negative modes. The vertical derivative of this representation
has an integrable majorant independent of the period on the bands
in Lemma 5.4(c). The value itself can depend on the period.
-/

noncomputable section
open Filter Set Real MeasureTheory Metric
open scoped Topology
namespace Gsqg.ExteriorZero

variable {w z : ℂ} {α δ u : ℝ}

def tube := {z : ℂ | 1/16 < z.re^2 - z.im^2 ∧ ‖z‖ < 3}

theorem tube_open : IsOpen tube :=
  (isOpen_lt (continuous_const (y := (1/16:ℝ))) (show Continuous fun z : ℂ => z.re^2 - z.im^2 by fun_prop)).inter
    (isOpen_lt (show Continuous fun z : ℂ => ‖z‖ by fun_prop) (continuous_const (y := (3:ℝ))))

theorem tube_neg (hz : z ∈ tube) : -z ∈ tube := by
  simpa [tube] using hz

theorem tube_of_region {p : Point} (hz : z ∈ ExteriorGaussian.region)
    (hp : p ∈ ExteriorGaussian.slab) : z - p.2 ∈ tube := by
  obtain ⟨hr,hi⟩ := ExteriorGaussian.separated hz hp
  rw [pow_two,Complex.mul_re] at hr
  exact ⟨by linarith,by linarith⟩

/-- Real and angular contributions to the modulus of the denominator. -/
theorem denominator (hw : |w.im| ≤ π) :
    exp w.re * (w.re^2 + w.im^2 / 4) ≤ ‖Complex.exp w - 1‖^2 := by
  have hr : w.re^2 ≤ 2 * Real.cosh w.re - 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (w.re/2))
      (Real.self_le_sinh_iff.mpr (abs_nonneg (w.re/2))) 2
    rw [← Real.abs_sinh,sq_abs,sq_abs] at h
    have he := Real.cosh_two_mul (w.re/2)
    rw [show 2 * (w.re/2) = w.re by ring] at he
    linarith [Real.cosh_sq_sub_sinh_sq (w.re/2)]
  have hi : w.im^2/4 ≤ 2 - 2 * Real.cos w.im := by
    have h : (1:ℝ)/8 ≤ 2/π^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2]
    linarith [Real.cos_le_one_sub_mul_cos_sq hw,mul_le_mul_of_nonneg_right h (sq_nonneg w.im)]
  have h := add_le_add hr hi
  rw [Real.cosh_eq,exp_neg] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.norm_exp,Complex.normSq_one,map_one,mul_one,Complex.exp_re]
  field_simp
  ring

def phase (δ : ℝ) (z : ℂ) (u : ℝ) := (δ:ℂ) * (u + z * Complex.I)

@[simp] theorem phase_re (δ : ℝ) (z : ℂ) (u : ℝ) :
    (phase δ z u).re = δ * (u - z.im) := by
  simp [phase,Complex.mul_re,sub_eq_add_neg]

@[simp] theorem phase_im (δ : ℝ) (z : ℂ) (u : ℝ) :
    (phase δ z u).im = δ * z.re := by simp [phase,Complex.mul_im]

def den (δ : ℝ) (z : ℂ) (u : ℝ) := Complex.exp (phase δ z u) - 1

theorem den_lower (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) (u : ℝ) :
    exp (phase δ z u).re * (δ^2 * (1+u^2)/80) ≤ ‖den δ z u‖^2 := by
  have hw : |(phase δ z u).im| ≤ π := by
    rw [phase_im,abs_mul,abs_of_pos hδ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ').trans
      ((Complex.abs_re_le_norm _).trans (by linarith [hz.2,Real.pi_gt_three]))
  refine le_trans ?_ (denominator hw)
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [phase_re,phase_im,mul_pow,mul_pow,mul_div_assoc,mul_div_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
  linarith [hz.1,sq_nonneg (u-2*z.im),sq_nonneg (u-z.im),sq_nonneg z.re,sq_nonneg z.im]

theorem den_ne (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) (u : ℝ) : den δ z u ≠ 0 := by
  intro h
  have he := den_lower hδ hδ' hz u
  rw [h,norm_zero] at he
  exact (show 0 < exp (phase δ z u).re * (δ^2 * (1+u^2)/80) by positivity).not_ge
    (by simpa using he)

def fraction (δ : ℝ) (z : ℂ) (u : ℝ) := (δ:ℂ) / den δ z u

def slope (δ : ℝ) (z : ℂ) (u : ℝ) :=
  -((δ:ℂ) * (Complex.exp (phase δ z u) * (δ * Complex.I))) / den δ z u ^ 2

theorem fraction_deriv (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) (u : ℝ) :
    HasDerivAt (fun w => fraction δ w u) (slope δ z u) z := by
  have h : HasDerivAt (fun w => phase δ w u) (δ * Complex.I) z := by
    simpa [phase] using ((((hasDerivAt_id' z).mul_const Complex.I).const_add (u:ℂ)).const_mul
      (δ:ℂ))
  have hd := h.cexp.sub_const 1
  simpa only [fraction,slope,den,zero_mul,zero_sub] using!
    (hasDerivAt_const z (δ:ℂ)).div hd (den_ne hδ hδ' hz u)

theorem slope_bound (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) (u : ℝ) :
    ‖slope δ z u‖ ≤ 80/(1+u^2) := by
  rw [slope,norm_div,norm_neg,norm_mul,norm_mul,norm_mul,Complex.norm_exp,
    Complex.norm_real,Real.norm_of_nonneg hδ.le,Complex.norm_I,mul_one,norm_pow]
  rw [div_le_div_iff₀ (by have := den_ne hδ hδ' hz u; positivity) (by positivity)]
  linarith [den_lower hδ hδ' hz u]

theorem fraction_bound (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) (u : ℝ) :
    ‖fraction δ z u‖ ≤ 10 * exp 2 * exp (-(δ/2*u)) := by
  have he : - (phase δ z u).re ≤ 4 + 2 * -(δ/2*u) := by
    rw [phase_re]
    have h := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Complex.abs_im_le_norm z)) hδ.le
    linarith [mul_le_mul_of_nonneg_left hz.2.le hδ.le]
  have hD := den_lower hδ hδ' hz u
  have hD' : δ^2 * exp (phase δ z u).re ≤ 80 * ‖den δ z u‖^2 := by
    linarith [mul_nonneg (exp_pos (phase δ z u).re).le (mul_nonneg (sq_nonneg δ) (sq_nonneg u))]
  rw [fraction,norm_div,Complex.norm_real,Real.norm_of_nonneg hδ.le,
    ← sq_le_sq₀ (by positivity) (by positivity),div_pow]
  calc
    _ ≤ 80 * exp (-(phase δ z u).re) := by
      rw [exp_neg,← div_eq_mul_inv,
        div_le_div_iff₀ (by have := den_ne hδ hδ' hz u; positivity) (exp_pos _)]
      exact hD'
    _ ≤ 100 * exp (4 + 2 * -(δ/2*u)) :=
      mul_le_mul (by norm_num) (exp_le_exp.mpr he) (exp_pos _).le (by norm_num)
    _ = _ := by
      rw [exp_add,show (4:ℝ) = 2+2 by norm_num,exp_add,two_mul,exp_add]
      ring

def major (α u : ℝ) := u^(1-α) * (80 / (1+u^2))

def cap (α δ u : ℝ) := 10 * exp 2 * (u^(1-α) * exp (-(δ/2*u)))

theorem major_integrable (hα : 0 < α) (ha : α < 1) : IntegrableOn (major α) (Ioi 0) := by
  have hm : Measurable (major α) := by unfold major; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun u : ℝ => u ^ (1-α)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    refine (hi.mul_const 80).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := hx.1
    rw [major,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (div_le_self (by norm_num)
      (le_add_of_nonneg_right (sq_nonneg x))) (by positivity)
  · have hi := integrableOn_Ioi_rpow_of_lt (show -1-α < -1 by linarith) zero_lt_one
    refine (hi.mul_const 80).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [major,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ x^(1-α) * (80 / x^2) := by gcongr; linarith
      _ = _ := by
        rw [show 1-α = -1-α+(2:ℕ) by norm_num; ring,Real.rpow_add hx',Real.rpow_natCast]
        field_simp

theorem cap_integrable (ha : α < 1) (hδ : 0 < δ) : IntegrableOn (cap α δ) (Ioi 0) := by
  have hi := (HeatKernel.laplace (show 0 < 2-α by linarith) (by positivity : 0 < δ/2)).1
  rw [show 2-α-1 = 1-α by ring] at hi
  exact hi.const_mul _

def sample (α δ : ℝ) (z : ℂ) (u : ℝ) := (u^(1-α):ℝ) • fraction δ z u
def sample' (α δ : ℝ) (z : ℂ) (u : ℝ) := (u^(1-α):ℝ) • slope δ z u
def half (α δ : ℝ) (z : ℂ) := ∫ u in Ioi 0, sample α δ z u
def half' (α δ : ℝ) (z : ℂ) := ∫ u in Ioi 0, sample' α δ z u

theorem sample_bound (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) (α : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioi 0), ‖sample α δ z u‖ ≤ cap α δ u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [sample,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (fraction_bound hδ hδ' hz u)
    (rpow_nonneg hu'.le (1-α))).trans_eq (by unfold cap; ring)

theorem sample'_bound (hδ : 0 < δ) (hδ' : δ ≤ 1) (α : ℝ) :
    ∀ᵐ u ∂volume.restrict (Ioi 0), ∀ z ∈ tube, ‖sample' α δ z u‖ ≤ major α u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  intro z hz
  rw [sample',norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (slope_bound hδ hδ' hz u) (rpow_nonneg hu'.le (1-α))

theorem sample_measurable (α δ : ℝ) (z : ℂ) : Measurable (sample α δ z) := by
  unfold sample fraction den phase
  fun_prop

theorem half_deriv (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) :
    HasDerivAt (half α δ) (half' α δ z) z := by
  have hm : Measurable (sample' α δ z) := by unfold sample' slope den phase; fun_prop
  have hi := (cap_integrable ha hδ).mono' (sample_measurable _ _ _).aestronglyMeasurable
    (sample_bound hδ hδ' hz α)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := sample α δ) (F' := sample' α δ) (tube_open.mem_nhds hz)
    (Eventually.of_forall fun _ => (sample_measurable _ _ _).aestronglyMeasurable)
    hi hm.aestronglyMeasurable (sample'_bound hδ hδ' α) (major_integrable hα ha) ?_).2
  exact ae_of_all _ fun u w hw => (fraction_deriv hδ hδ' hw u).const_smul (u^(1-α):ℝ)

theorem half_bound (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) :
    ‖half α δ z‖ ≤ ∫ u in Ioi 0, cap α δ u :=
  norm_integral_le_of_norm_le (cap_integrable ha hδ) (sample_bound hδ hδ' hz α)

theorem half'_bound (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) :
    ‖half' α δ z‖ ≤ ∫ u in Ioi 0, major α u :=
  norm_integral_le_of_norm_le (major_integrable hα ha)
    ((sample'_bound hδ hδ' α).mono fun _ h => h z hz)

def prefactor (α : ℝ) := (2*π*Gamma (2-α))⁻¹
def kernel (α δ : ℝ) (z : ℂ) := (prefactor α : ℂ) * (half α δ z + half α δ (-z))
def kernel' (α δ : ℝ) (z : ℂ) := (prefactor α : ℂ) * (half' α δ z - half' α δ (-z))

theorem kernel_deriv (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) :
    HasDerivAt (kernel α δ) (kernel' α δ z) z := by
  have hd := (half_deriv hα ha hδ hδ' (tube_neg hz)).comp z (hasDerivAt_id' z).neg
  simpa [Function.comp_def,kernel,kernel',sub_eq_add_neg] using!
    ((half_deriv hα ha hδ hδ' hz).add hd).const_mul (prefactor α : ℂ)

def size (α δ : ℝ) := |prefactor α| * (2 * ∫ u in Ioi 0, cap α δ u)
def cost (α : ℝ) := |prefactor α| * (2 * ∫ u in Ioi 0, major α u)

theorem kernel_bound (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) :
    ‖kernel α δ z‖ ≤ size α δ := by
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,size,two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (half_bound ha hδ hδ' hz) (half_bound ha hδ hδ' (tube_neg hz)))) (abs_nonneg _)

theorem kernel'_bound (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : z ∈ tube) :
    ‖kernel' α δ z‖ ≤ cost α := by
  rw [kernel',norm_mul,Complex.norm_real,Real.norm_eq_abs,cost,two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (half'_bound hα ha hδ hδ' hz) (half'_bound hα ha hδ hδ' (tube_neg hz)))) (abs_nonneg _)

section Fourier

/-- Positive multiples of the vertical mesh. -/
def freq (δ : ℝ) (n : ℕ) := δ * (n+1)
def osc (δ v : ℝ) (n : ℕ) := Complex.exp (-((freq δ n * v : ℝ):ℂ) * Complex.I)
def wave (α δ v : ℝ) (n : ℕ) :=
  ((freq δ n ^ (-(2-α)) : ℝ):ℂ) * osc δ v n
def term (α δ v : ℝ) (n : ℕ) (u : ℝ) :=
  ((δ * (u^(1-α) * exp (-(freq δ n * u))) : ℝ):ℂ) * osc δ v n

theorem freq_pos (hδ : 0 < δ) (n : ℕ) : 0 < freq δ n := by unfold freq; positivity

theorem osc_unit (δ v : ℝ) (n : ℕ) : ‖osc δ v n‖ = 1 := by simp [osc,Complex.norm_exp]

theorem geometric (hw : 0 < w.re) :
    (∑' n : ℕ, Complex.exp (-w) ^ (n+1)) = (Complex.exp w - 1)⁻¹ := by
  have h : ‖Complex.exp (-w)‖ < 1 := by
    rw [Complex.norm_exp,Complex.neg_re,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hw
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one h,Complex.exp_neg,← mul_inv,
    sub_mul,one_mul,inv_mul_cancel₀ (Complex.exp_ne_zero _)]

theorem term_eq (α δ v u : ℝ) (n : ℕ) :
    term α δ v n u =
      ((u^(1-α):ℝ):ℂ) * δ * (Complex.exp (-phase δ v u))^(n+1) := by
  have he : ((n+1:ℕ):ℂ) * (-phase δ v u) =
      ((-(freq δ n * u):ℝ):ℂ) + -((freq δ n * v:ℝ):ℂ) * Complex.I := by
    unfold phase freq
    push_cast
    ring
  rw [← Complex.exp_natCast_mul,he,Complex.exp_add,term,osc,
    Complex.ofReal_mul δ,Complex.ofReal_mul (u^(1-α)),Complex.ofReal_exp]
  ring

theorem geometric_sample (hδ : 0 < δ) (hu : 0 < u) (α v : ℝ) :
    sample α δ v u = ∑' n : ℕ, term α δ v n u := by
  have h : 0 < (phase δ (v:ℂ) u).re := by simp [mul_pos hδ hu]
  simp_rw [term_eq]
  rw [tsum_mul_left,geometric h,sample,Complex.real_smul,fraction,den,div_eq_mul_inv,mul_assoc]

theorem term_integral (ha : α < 1) (hδ : 0 < δ) (v : ℝ) (n : ℕ) :
    IntegrableOn (term α δ v n) (Ioi 0) ∧
      (∫ u in Ioi 0, term α δ v n u) = ((δ * Gamma (2-α):ℝ):ℂ) * wave α δ v n ∧
      (∫ u in Ioi 0, ‖term α δ v n u‖) = (δ * Gamma (2-α)) * freq δ n ^ (-(2-α)) := by
  have h := HeatKernel.laplace (show 0 < 2-α by linarith) (freq_pos hδ n)
  rw [show 2-α-1 = 1-α by ring] at h
  refine ⟨(h.1.const_mul δ).ofReal.mul_const _,?_,?_⟩
  · unfold term wave
    rw [integral_mul_const,integral_complex_ofReal,integral_const_mul,h.2]
    push_cast
    ring
  · have he : (∫ u in Ioi 0, ‖term α δ v n u‖) =
        ∫ u in Ioi 0, δ * (u^(1-α) * exp (-(freq δ n * u))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu' : 0 < u := hu
      rw [term,norm_mul,osc_unit,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [he,integral_const_mul,h.2]
    ring

theorem power_summable (ha : α < 1) (hδ : 0 < δ) :
    Summable fun n : ℕ => freq δ n ^ (-(2-α)) := by
  have hs := Real.summable_nat_rpow.mpr (by linarith : -(2-α) < -1)
  refine (((summable_nat_add_iff 1).mpr hs).mul_left (δ ^ (-(2-α)))).congr ?_
  intro n
  rw [freq,Real.mul_rpow hδ.le (by positivity),Nat.cast_add,Nat.cast_one]

theorem summable_wave (ha : α < 1) (hδ : 0 < δ) (v : ℝ) : Summable (wave α δ v) := by
  apply (power_summable ha hδ).of_norm_bounded
  intro n
  have := freq_pos hδ n
  rw [wave,norm_mul,osc_unit,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem half_series (ha : α < 1) (hδ : 0 < δ) (v : ℝ) :
    half α δ v = ((δ * Gamma (2-α):ℝ):ℂ) * ∑' n : ℕ, wave α δ v n := by
  have hi := term_integral ha hδ v
  have hs : Summable (fun n => ∫ u in Ioi 0, ‖term α δ v n u‖) :=
    ((power_summable ha hδ).mul_left (δ * Gamma (2-α))).congr fun n => (hi n).2.2.symm
  have he : half α δ v = ∫ u in Ioi 0, ∑' n : ℕ, term α δ v n u :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hu => geometric_sample hδ hu α v
  rw [he,← integral_tsum_of_summable_integral_norm (fun n => (hi n).1) hs,← tsum_mul_left]
  exact tsum_congr fun n => (hi n).2.1

/-- The vertical Fourier series omits exactly the pair (0,0). -/
def vertical (α δ v : ℝ) (m : ℤ) : ℂ :=
  if m = 0 then 0 else
    ((|δ*(m:ℝ)| ^ (-(2-α)) : ℝ) : ℂ) * Complex.exp ((δ*(m:ℝ)*v:ℝ)*Complex.I)

theorem vertical_pos (hδ : 0 < δ) (α v : ℝ) (n : ℕ) :
    vertical α δ v ((n+1:ℕ):ℤ) = wave α δ (-v) n := by
  rw [vertical,ite_eq_right (show ((n+1:ℕ):ℤ) ≠ 0 by omega), Int.cast_natCast,
    abs_of_pos (by positivity),wave,osc,freq]
  simp only [Nat.cast_add,Nat.cast_one,mul_neg,neg_neg,Complex.ofReal_neg]

theorem vertical_neg (hδ : 0 < δ) (α v : ℝ) (n : ℕ) :
    vertical α δ v (-((n+1:ℕ):ℤ)) = wave α δ v n := by
  rw [vertical,ite_eq_right (show -((n+1:ℕ):ℤ) ≠ 0 by omega), Int.cast_neg,Int.cast_natCast,
    mul_neg,abs_neg,abs_of_pos (by positivity),neg_mul,wave,osc,freq]
  simp only [Nat.cast_add,Nat.cast_one,Complex.ofReal_neg]

theorem vertical_sum (ha : α < 1) (hδ : 0 < δ) (v : ℝ) :
    Summable (vertical α δ v) ∧ (∑' m : ℤ, vertical α δ v m) =
      (∑' n : ℕ, wave α δ (-v) n) + (∑' n : ℕ, wave α δ v n) := by
  have hp : Summable (fun n : ℕ => vertical α δ v n) := by
    apply (summable_nat_add_iff 1).mp
    simp_rw [vertical_pos hδ]
    exact summable_wave ha hδ _
  have hn : Summable (fun n : ℕ => vertical α δ v (-n)) := by
    apply (summable_nat_add_iff 1).mp
    simp_rw [vertical_neg hδ]
    exact summable_wave ha hδ _
  refine ⟨Summable.of_nat_of_neg hp hn,?_⟩
  rw [Summable.tsum_of_nat_of_neg hp hn,hp.tsum_eq_zero_add,hn.tsum_eq_zero_add]
  simp only [vertical_pos hδ,vertical_neg hδ, Nat.cast_zero,neg_zero,
    show vertical α δ v 0 = 0 by simp [vertical],zero_add,sub_zero]

/-- With P = 2π/δ, the factor in front is exactly 1/P. -/
theorem kernel_series (ha : α < 1) (hδ : 0 < δ) (v : ℝ) :
    kernel α δ v = (((2*π/δ:ℝ)⁻¹):ℂ) * ∑' m : ℤ, vertical α δ v m := by
  have hh : 0 < 2-α := by linarith
  have hg : 0 < Gamma (2-α) := by positivity
  have he : prefactor α * (δ * Gamma (2-α)) = (2*π/δ)⁻¹ := by
    unfold prefactor
    field_simp
  rw [kernel,← Complex.ofReal_neg,half_series ha hδ,half_series ha hδ,
    (vertical_sum ha hδ v).2,← Complex.ofReal_inv,← he,Complex.ofReal_mul (prefactor α)]
  ring

end Fourier

section Convolution

open ExteriorGaussian
variable {P : ℝ}

/-- Integration over the source is over a single horizontal cell.
The source is represented by its zero extension to the plane. -/
def termSource (K : ℂ → ℂ) (θ : Source) (z : ℂ) (p : Point) :=
  θ p • K (z - p.2)

def convolve (K : ℂ → ℂ) (θ : Source) (z : ℂ) := ∫ p in slab, termSource K θ z p

def coefficient (α δ P : ℝ) (θ : Source) (z : ℂ) :=
  ((δ^(-α) / P : ℝ):ℂ) * convolve (kernel α δ) θ z

theorem termSource_measurable {K : ℂ → ℂ} (hc : ContinuousOn K tube) (θ : Source)
    (hz : z ∈ region) : AEStronglyMeasurable (termSource K θ z) (volume.restrict slab) := by
  have hj : ContinuousOn (fun p : Point => K (z - p.2)) slab :=
    hc.comp (show Continuous (fun p : Point => z - (p.2:ℂ)) by fun_prop).continuousOn
      (fun _ hp => tube_of_region hz hp)
  exact (Lp.stronglyMeasurable θ).aestronglyMeasurable.smul (hj.aestronglyMeasurable measurable_slab)

theorem termSource_bound {K : ℂ → ℂ} {M : ℝ} (hb : ∀ v ∈ tube, ‖K v‖ ≤ M) (θ : Source) :
    ∀ᵐ p ∂volume.restrict slab, ∀ z ∈ region, ‖termSource K θ z p‖ ≤ ‖θ p‖ * |M| := by
  filter_upwards [ae_restrict_mem measurable_slab] with p hp
  intro z hz
  rw [termSource,norm_smul]
  exact mul_le_mul_of_nonneg_left ((hb _ (tube_of_region hz hp)).trans (le_abs_self _))
    (norm_nonneg _)

theorem termSource_integrable {K : ℂ → ℂ} {M : ℝ} (hc : ContinuousOn K tube)
    (hb : ∀ v ∈ tube, ‖K v‖ ≤ M) (θ : Source) (hz : z ∈ region) :
    IntegrableOn (termSource K θ z) slab :=
  ((memLp_one_iff_integrable.mp (Lp.memLp θ)).norm.integrableOn.mul_const |M|).mono'
    (termSource_measurable hc θ hz) ((termSource_bound hb θ).mono fun _ h => h z hz)

theorem convolve_bound {K : ℂ → ℂ} {M : ℝ} (hb : ∀ v ∈ tube, ‖K v‖ ≤ M)
    (θ : Source) (hz : z ∈ region) : ‖convolve K θ z‖ ≤ ‖θ‖ * |M| := by
  have hi := (memLp_one_iff_integrable.mp (Lp.memLp θ)).norm
  refine (norm_integral_le_of_norm_le (hi.integrableOn.mul_const |M|)
    ((termSource_bound hb θ).mono fun _ h => h z hz)).trans ?_
  rw [integral_mul_const,L1.norm_eq_integral_norm]
  exact mul_le_mul_of_nonneg_right
    (setIntegral_le_integral hi (ae_of_all _ fun _ => norm_nonneg _)) (abs_nonneg _)

theorem holomorphic (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    DifferentiableOn ℂ (kernel α δ) tube :=
  fun _ hz => (kernel_deriv hα ha hδ hδ' hz).differentiableAt.differentiableWithinAt

theorem deriv_bound (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (v : ℂ) (hv : v ∈ tube) : ‖deriv (kernel α δ) v‖ ≤ cost α := by
  rw [(kernel_deriv hα ha hδ hδ' hv).deriv]
  exact kernel'_bound hα ha hδ hδ' hv

theorem coefficient_deriv (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (P : ℝ) (θ : Source) (hz : z ∈ region) :
    HasDerivAt (coefficient α δ P θ)
      (((δ^(-α) / P : ℝ):ℂ) * convolve (deriv (kernel α δ)) θ z) z := by
  have hf := holomorphic hα ha hδ hδ'
  have hi := (memLp_one_iff_integrable.mp (Lp.memLp θ)).norm
  apply HasDerivAt.const_mul
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := termSource (kernel α δ) θ) (F' := termSource (deriv (kernel α δ)) θ)
    (open_region.mem_nhds hz)
    ((show ∀ᶠ y in 𝓝 z, y ∈ region from open_region.mem_nhds hz).mono fun _ hw => termSource_measurable hf.continuousOn θ hw)
    (termSource_integrable hf.continuousOn (fun _ hv => kernel_bound ha hδ hδ' hv) θ hz)
    (termSource_measurable (hf.deriv tube_open).continuousOn θ hz)
    (termSource_bound (deriv_bound hα ha hδ hδ') θ) (hi.integrableOn.mul_const _) ?_).2
  filter_upwards [ae_restrict_mem measurable_slab] with p hp
  intro w hw
  have hv := tube_of_region hw hp
  have hd := (hf.differentiableAt (tube_open.mem_nhds hv)).hasDerivAt
  simpa only [Function.comp_def,termSource,mul_one] using!
    (hd.comp w ((hasDerivAt_id' w).sub_const (p.2:ℂ))).const_smul (θ p)

theorem coefficient_bound (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hP : 0 < P) (θ : Source) (hz : z ∈ region) :
    ‖deriv (coefficient α δ P θ) z‖ ≤ |cost α| * δ^(-α) * (‖θ‖ / P) := by
  rw [(coefficient_deriv hα ha hδ hδ' P θ hz).deriv,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (convolve_bound (deriv_bound hα ha hδ hδ') θ hz)
    (by positivity : 0 ≤ δ^(-α)/P)).trans_eq (by ring)

theorem coefficient_sub (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (P : ℝ) (θ ψ : Source) (hz : z ∈ region) :
    coefficient α δ P θ z - coefficient α δ P ψ z = coefficient α δ P (θ-ψ) z := by
  have hi (q : Source) := termSource_integrable (holomorphic hα ha hδ hδ').continuousOn
    (fun _ hv => kernel_bound ha hδ hδ' hv) q hz
  unfold coefficient convolve
  rw [← mul_sub,← integral_sub (hi θ) (hi ψ)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub θ ψ)] with p hp
  simp only [termSource,hp,Pi.sub_apply,sub_smul]

/-- A first vertical derivative already has a period-independent
bound on the larger set, before invoking the Cauchy inequality. -/
theorem higher_bound (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hP : 0 < P) (θ : Source) (hz : z ∈ centres) (n : ℕ) :
    ‖iteratedDeriv (n+1) (coefficient α δ P θ) z‖ ≤
      n.factorial * (20:ℝ)^n * |cost α| * δ^(-α) * (‖θ‖ / P) := by
  have hf : DifferentiableOn ℂ (coefficient α δ P θ) region :=
    fun _ hy => (coefficient_deriv hα ha hδ hδ' P θ hy).differentiableAt.differentiableWithinAt
  rw [iteratedDeriv_succ']
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1/20)
    ((hf.deriv open_region).diffContOnCl_ball (closedBall_region hz))
    (fun _ hy => coefficient_bound hα ha hδ hδ' hP θ (closedBall_region hz
      (sphere_subset_closedBall hy)))
  refine h.trans_eq ?_
  rw [div_pow,one_pow,div_div_eq_mul_div,div_one]
  ring

theorem higher_difference (hα : 0 < α) (ha : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hP : 0 < P) (θ ψ : Source) (hz : z ∈ centres) (n : ℕ) :
    ‖iteratedDeriv (n+1) (coefficient α δ P θ) z - iteratedDeriv (n+1) (coefficient α δ P ψ) z‖ ≤
      n.factorial * (20:ℝ)^n * |cost α| * δ^(-α) * (‖θ-ψ‖ / P) := by
  have hr := open_region.mem_nhds (closedBall_region hz (mem_closedBall_self (by norm_num)))
  have hf (q) : DifferentiableOn ℂ (coefficient α δ P q) region :=
    fun _ hy => (coefficient_deriv hα ha hδ hδ' P q hy).differentiableAt.differentiableWithinAt
  have he : coefficient α δ P θ - coefficient α δ P ψ =ᶠ[𝓝 z] coefficient α δ P (θ-ψ) := by
    filter_upwards [hr] with y hy using coefficient_sub hα ha hδ hδ' P θ ψ hy
  rw [← iteratedDeriv_sub ((hf θ).analyticAt hr).contDiffAt ((hf ψ).analyticAt hr).contDiffAt,
    he.iteratedDeriv_eq]
  exact higher_bound hα ha hδ hδ' hP _ hz n

/-- The real zero coefficient uses the literal series with the single
pair (0,0) removed. The normalized horizontal average gives a second
factor 1/P in addition to that in the vertical kernel. -/
theorem coefficient_real (ha : α < 1) (hδ : 0 < δ) (θ : Source) (Y : ℝ) :
    let P := 2*π/δ
    coefficient α δ P θ Y = ((δ^(-α) / P : ℝ):ℂ) *
      ∫ p in slab, θ p • (((P⁻¹:ℝ):ℂ) * ∑' m : ℤ, vertical α δ (Y-p.2) m) := by
  unfold coefficient convolve
  congr 1
  apply setIntegral_congr_fun measurable_slab
  intro p _
  rw [termSource,← Complex.ofReal_sub,kernel_series ha hδ,← Complex.ofReal_inv]

end Convolution

section Grid
open FirstScale ExteriorGaussian

variable {N : ℕ} {f c₁ L γ : ℝ} {J : Type*}

def const (α : ℝ) :=
  max |cost α| (max (ExteriorImages.constant α 0) (ExteriorImages.constant α 1))

/-- Retain the actual zero potential. The weight ignores this single
value, while the composition can still see its vertical derivative. -/
def frequency (α f : ℝ) (N : ℕ) (θ : Source) (ξ : ℝ) : ℂ → ℂ :=
  if ξ = 0 then coefficient α (f/N) (ExteriorImages.period f N) θ
    else ExteriorImages.coefficient α (f/N) (ExteriorImages.period f N) ξ θ

def valueMode (α f : ℝ) (N : ℕ) (q : J → Source) (y : J → ℂ) (j : J) (ξ : ℝ) :=
  frequency α f N (q j) ξ (y j)

def verticalMode (α f : ℝ) (N : ℕ) (q : J → Source) (y : J → ℂ) (j : J) (ξ : ℝ) :=
  deriv (frequency α f N (q j) ξ) (y j)

theorem const_nonneg (α : ℝ) : 0 ≤ const α :=
  (abs_nonneg _).trans (le_max_left _ _)

/-- Combine the true horizontal zero derivative with the nonzero
image sum. The density before taking a derivative at zero is unused. -/
theorem all_modes (hα : 0 < α) (ha : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hp : 16 ≤ ExteriorImages.period f N) (hδ' : f/N ≤ 1) (hγ : γ ≤ 1/16)
    {q : J → Source} {y : J → ℂ} (hy : ∀ j, y j ∈ centres)
    (h : ∀ j, Rough (ExteriorImages.period f N) γ c₁ L (q j)) :
    ExteriorLattice.Bounds α f (const α * (f/N)^(-α) * exp (-(c₁*L))) N
      (valueMode α f N q y) (verticalMode α f N q y) := by
  have hP : 0 < ExteriorImages.period f N := by linarith
  have hδ : 0 < f/N := by positivity
  let Z := fun j => deriv (coefficient α (f/N) (ExteriorImages.period f N) (q j)) (y j)
  have hZ (j) : ‖Z j‖ ≤ const α * (f/N)^(-α) * exp (-(c₁*L)) := by
    have hr := closedBall_region (hy j) (mem_closedBall_self (by norm_num))
    have hm := (div_le_iff₀' hP).mpr ((h j).mass hγ hP.le)
    apply (coefficient_bound hα ha hδ hδ' hP (q j) hr).trans
    have hh : |cost α| ≤ const α := le_max_left _ _
    have := const_nonneg α
    gcongr
  have hi := ExteriorImages.with_zero (K := const α) (Z := Z) ha hf hN hp hγ h hy
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hZ
  refine ⟨hi.nonneg,?_,?_⟩
  · intro j
    simpa only [verticalMode,frequency,ite_true,Z] using hZ j
  · intro n hn j
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hk : f * ((n:ℝ)/N) ≠ 0 := by positivity
    simpa only [valueMode,verticalMode,frequency,ExteriorImages.derivativeMode,ite_eq_right hk,
      ExteriorImages.mode,iteratedDeriv_zero,iteratedDeriv_one] using hi.modes n hn j

/-- Step 3, (st:psiper), without any unproved low or high mode
inequalities imposed on the Fourier data. -/
theorem psiper [Nonempty J] {c C : ℝ} (hα : 0 < α) (ha : α < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (hc₁ : 0 < c₁) :
    ∀ᶠ L : ℝ in atTop, ∀ {f γ : ℝ}, f ∈ Icc c C → γ ≤ 1/16 →
      ∀ {q : J → Source} {y : J → ℂ}, (∀ j, y j ∈ centres) →
      let N := waveCount α L
      (∀ j, Rough (ExteriorImages.period f N) γ c₁ L (q j)) →
      let ψ := ExteriorLattice.weighted f (valueMode α f N q y) (verticalMode α f N q y)
      ∃ hN : 0 < N, Integrable ψ (Mixed.first N hN) ∧
        (∫ k, ψ k ∂Mixed.first N hN) ≤ exp (-(c₁*L)/2) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop C,
    ExteriorImages.period_eventual hα ha C,
    ExteriorLattice.psiper (P := J) hα ha hc hc' (const_nonneg α) hc₁] with L hL hC hp he
  intro f γ hf hγ q y hy N h
  have hf' := hc.trans_le hf.1
  have hl : L ≤ (N:ℝ) := (waveCount_bounds hα ha hL).2.1
  have hn : 0 < (N:ℝ) := by linarith
  have hN : 0 < N := by exact_mod_cast hn
  have hδ' := (div_le_one hn).mpr (hf.2.trans (hC.trans hl))
  exact he hf.1 _ _ (all_modes hα ha hf' hN (hp hf' hf.2) hδ' hγ hy h)

theorem difference_modes {M : ℝ} (hα : 0 < α) (ha : α < 1) (hf : 0 < f)
    (hN : 0 < N) (hp : 16 ≤ ExteriorImages.period f N) (hδ' : f/N ≤ 1)
    {q r : J → Source} {y : J → ℂ} (hy : ∀ j, y j ∈ centres)
    (hm : 0 ≤ M) (hd : ∀ j, ‖q j-r j‖ ≤ M) :
    ExteriorLattice.Bounds α f (const α * (f/N)^(-α) * (M / ExteriorImages.period f N)) N
      (valueMode α f N q y - valueMode α f N r y)
      (verticalMode α f N q y - verticalMode α f N r y) := by
  have hP : 0 < ExteriorImages.period f N := by linarith
  have hδ : 0 < f/N := by positivity
  have hK := const_nonneg α
  refine ⟨by positivity,?_,?_⟩
  · intro j
    have h0 : |cost α| ≤ const α := le_max_left _ _
    have h := higher_difference hα ha hδ hδ' hP (q j) (r j) (hy j) 0
    simp only [Pi.sub_apply,verticalMode,frequency,ite_true]
    simp only [zero_add,iteratedDeriv_one,Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul] at h
    exact h.trans (by gcongr; apply hd)
  · intro n hn j
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hk : f * ((n:ℝ)/N) ≠ 0 := by positivity
    have h (i : ℕ) (hi : ExteriorImages.constant α i ≤ const α) :
        let k := f * ((n:ℝ)/N)
        ‖ExteriorImages.mode α f N (q j) (y j) i k -
            ExteriorImages.mode α f N (r j) (y j) i k‖ ≤
          const α * (f/N)^(-α) * (M / ExteriorImages.period f N) * |k|^(α-1) * exp (-|k|/8) := by
      exact (ExteriorImages.grid_difference ha hf hN hp (q j) (r j) (hy j) hn i).trans
        (by gcongr; apply hd)
    have h0 : ExteriorImages.constant α 0 ≤ const α :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h1 : ExteriorImages.constant α 1 ≤ const α :=
      (le_max_right _ _).trans (le_max_right _ _)
    simpa only [Pi.sub_apply,valueMode,verticalMode,frequency,ite_eq_right hk,ExteriorImages.mode,
      iteratedDeriv_one,iteratedDeriv_zero] using And.intro (h 0 h0) (h 1 h1)

/-- The weighted norm of a difference is Lipschitz at fixed scale.
M can be the supremum over time of the rescaled-cell L¹ distances.
The derivative at the true horizontal zero is included. -/
theorem weighted_difference [Nonempty J] {M c : ℝ} (hα : 0 < α) (ha : α < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hf : c ≤ f)
    (hN : 0 < N) (hp : 16 ≤ ExteriorImages.period f N) (hδ' : f/N ≤ 1)
    {q r : J → Source} {y : J → ℂ} (hy : ∀ j, y j ∈ centres)
    (hm : 0 ≤ M) (hd : ∀ j, ‖q j-r j‖ ≤ M) :
    let ψ := ExteriorLattice.weighted f (valueMode α f N q y - valueMode α f N r y)
      (verticalMode α f N q y - verticalMode α f N r y)
    Integrable ψ (Mixed.first N hN) ∧ (∫ k, ψ k ∂Mixed.first N hN) ≤
      (ExteriorLattice.cost c * const α * (f/N)^(-α) * (N:ℝ)^3 / ExteriorImages.period f N) * M := by
  have h := difference_modes hα ha (hc.trans_le hf) hN hp hδ' hy hm hd
  obtain ⟨hi,hi'⟩ := h.integral hN hα ha hc hc' hf
  exact ⟨hi,hi'.trans_eq (by ring)⟩

end Grid
end Gsqg.ExteriorZero
