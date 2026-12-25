module

public import Gsqg.GevreyBump
public import Gsqg.Partials
public import Gsqg.ClockCoefficients
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# The compact Gevrey part of the exterior field (Lemma 5.4 a,b)

The unit of frequency in `st:Psisharp` is radians per unit length. The
angular Fourier density therefore contains the factor (2π)⁻¹. Our estimates
are for the actual continuous transform, before conversion to the mixed
frequency measure. In the estimates C denotes C′ in `st:gev` and B denotes
R_b D^(-α/2). The cut-off order is N = q_*.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform Topology

namespace Gsqg.ExteriorSmooth

/-- Lebesgue density in the angular-frequency convention. -/
def hat (g : ℝ → ℂ) (ξ : ℝ) : ℂ := (2*π : ℝ)⁻¹ • 𝓕 g (ξ/(2*π))

theorem hat_eq (g : ℝ → ℂ) (ξ : ℝ) :
    hat g ξ = (2*π : ℝ)⁻¹ • ∫ x : ℝ, Complex.exp (-Complex.I * ξ * x) * g x := by
  rw [hat, Real.fourier_eq']
  apply congrArg (fun z : ℂ => (2*π : ℝ)⁻¹ • z)
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, Real.inner_apply, show -2*π*(x*(ξ/(2*π))) = -(ξ*x) by
    have := Real.pi_pos
    field_simp]
  push_cast
  rw [show -(↑ξ * ↑x) * Complex.I = -Complex.I * ↑ξ * ↑x by ring]

/-- Smooth horizontal slice, extended by zero through the collar. -/
structure Slice (R : ℝ) (g : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  support : Function.support g ⊆ Icc (-(2*R)) (2*R)

variable {R C B d Ξ M : ℝ} {g : ℝ → ℂ} {N q : ℕ}

theorem Slice.supp (h : Slice R g) (n : ℕ) :
    Function.support (iteratedDeriv n g) ⊆ Icc (-(2*R)) (2*R) := by
  intro x hx
  apply closure_minimal h.support isClosed_Icc
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) (f := g) n
  intro hn
  change iteratedFDeriv ℝ n g x = 0 at hn
  exact hx (by rw [iteratedDeriv_eq_iteratedFDeriv, hn]; rfl)

theorem Slice.int (h : Slice R g) (n : ℕ) : Integrable (iteratedDeriv n g) := by
  exact (h.smooth.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (h.supp n) isClosed_Icc))

theorem Slice.integrable (h : Slice R g) : Integrable g := by
  simpa using h.int 0

theorem Slice.continuous_hat (h : Slice R g) : Continuous (hat g) := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h.integrable
  exact (continuous_const (y := (2*π : ℝ)⁻¹)).smul (hc.comp (continuous_id.div_const (2*π)))

theorem Slice.moment (h : Slice R g) (n : ℕ) (ξ : ℝ) :
    hat (iteratedDeriv n g) ξ = (Complex.I * (ξ : ℂ)) ^ n * hat g ξ := by
  rw [hat,hat,Real.fourier_iteratedDeriv (N := ⊤) h.smooth (fun m _ => h.int m)
    (by simp)]
  simp only [smul_eq_mul]
  have he : (2 * (π : ℂ) * Complex.I * ((ξ / (2 * π) : ℝ) : ℂ)) = Complex.I * ξ := by
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
  rw [he, mul_smul_comm]

/-- Integration by parts n times with the 2π factors cancelled exactly. -/
theorem Slice.moment_le (h : Slice R g) (hR : 0 < R) (n : ℕ) (ξ : ℝ)
    (hM : ∀ x, ‖iteratedDeriv n g x‖ ≤ M) :
    |ξ|^n * ‖hat g ξ‖ ≤ 2*R*M := by
  have he := congrArg norm (h.moment n ξ)
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at he
  rw [← he,hat,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hp := Real.pi_pos
  have hM₀ := (norm_nonneg _).trans (hM 0)
  let F := (Icc (-(2*R)) (2*R)).indicator (fun _ => M)
  have hF : Integrable F :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hd : ∀ x, ‖iteratedDeriv n g x‖ ≤ F x := by
    intro x
    by_cases hx : x ∈ Icc (-(2*R)) (2*R)
    · rw [show F x = M from indicator_of_mem hx _]
      exact hM x
    · have hz : iteratedDeriv n g x = 0 := by
        by_contra hn
        exact hx (h.supp n hn)
      simp [F, hx, hz]
  refine (mul_le_mul_of_nonneg_left
    ((Real.norm_fourier_le_integral_norm _ _).trans
      (integral_mono (h.int n).norm hF hd)) (by positivity)).trans ?_
  unfold F
  rw [integral_indicator_const _ measurableSet_Icc,volume_real_Icc_of_le
    (neg_le_self (by positivity)),smul_eq_mul,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hR.le hM₀) (sub_nonneg.mpr Real.two_le_pi)]

/-- The length-q Taylor coefficient receives n further horizontal derivatives.
The factorial is for the total order. -/
def Gevrey (C B d : ℝ) (q : ℕ) (g : ℝ → ℂ) : Prop :=
  ∀ n x, ‖iteratedDeriv n g x‖ ≤ C*B*(C/d)^(q+n) * (Nat.factorial (q+n) : ℝ)^2

def ratio (C d : ℝ) (N : ℕ) := (4*C*(N:ℝ)^2)/d

theorem ratio_nonneg (hC : 0 ≤ C) (hd : 0 < d) (N : ℕ) : 0 ≤ ratio C d N := by
  unfold ratio
  positivity

theorem Gevrey.bound (hg : Gevrey C B d q g) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    {n : ℕ} (hqn : q+n ≤ 2*N) (x : ℝ) :
    ‖iteratedDeriv n g x‖ ≤ C*B*(ratio C d N)^(q+n) := by
  have hfac : (Nat.factorial (q+n) : ℝ) ≤ (2*(N:ℝ))^(q+n) := by
    exact_mod_cast (Nat.factorial_le_pow (q+n)).trans (Nat.pow_le_pow_left hqn _)
  refine (hg n x).trans ?_
  calc
    _ ≤ C*B*(C/d)^(q+n) * ((2*(N:ℝ))^(q+n))^2 := by gcongr
    _ = C*B*(C/d * (2*(N:ℝ))^2)^(q+n) := by rw [mul_pow _ ((2*(N:ℝ))^2),pow_right_comm]; ring
    _ = _ := by rw [show C/d * (2*(N:ℝ))^2 = ratio C d N by unfold ratio; ring]

theorem Gevrey.moment_le (hg : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    {n : ℕ} (hqn : q+n ≤ 2*N) (ξ : ℝ) :
    |ξ|^n * ‖hat g ξ‖ ≤ (2*R*C*B)*(ratio C d N)^(q+n) :=
  (hs.moment_le hR n ξ (hg.bound hC hB hd hqn)).trans_eq (by ring)

/-- Parameter choice from the proof of 5.4, valid for the integer part
of 10 M and for d = D/(100 M). -/
theorem ratio_scale {D : ℝ} (hM : 0 < M) (hD : 0 < D) (hC : 0 ≤ C)
    (hN : (N:ℝ) ≤ 10*M) :
    ratio C (D/(100*M)) N ≤
      Real.exp (-2) * (Real.exp 2 * 40000*C*M^3/D) := by
  have h : Real.exp (-2) * (Real.exp 2 * 40000*C*M^3/D) = 40000*C*M^3/D := by
    rw [Real.exp_neg]
    field_simp
  rw [h,ratio,div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hD.le
  calc
    _ ≤ 4*C*(10*M)^2 * (100*M) := by gcongr
    _ = _ := by ring

theorem Gevrey.tail_moment (hg : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hΞ : 0 < Ξ) (hΞ' : Ξ ≤ 1) (hr : ratio C d N ≤ Real.exp (-2)*Ξ)
    (hq : q ≤ N) {i : ℕ} (hi : i ≤ N) {ξ : ℝ} (hξ : Ξ ≤ |ξ|) :
    |ξ|^i * ‖hat g ξ‖ ≤ 2*R*C*B * Real.exp (-2*N) := by
  have hr₀ := ratio_nonneg hC hd N
  have hr₁ : ratio C d N ≤ 1 := hr.trans
    ((mul_le_of_le_one_right (Real.exp_pos _).le hΞ').trans (Real.exp_le_one_iff.mpr (by norm_num)))
  have hp : Ξ^N * |ξ|^i ≤ |ξ|^N := by
    rcases le_total |ξ| 1 with h|h
    · exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg _) h)).trans (pow_le_pow_left₀ hΞ.le hξ N)
    · exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hΞ.le hΞ')).trans
        (pow_le_pow_right₀ h hi)
  apply le_of_mul_le_mul_left _ (pow_pos hΞ N)
  calc
    _ = Ξ^N * |ξ|^i * ‖hat g ξ‖ := by ring
    _ ≤ |ξ|^N * ‖hat g ξ‖ := by gcongr
    _ ≤ (2*R*C*B)*(ratio C d N)^(q+N) :=
      hg.moment_le hs hR hC hB hd (by omega) ξ
    _ ≤ (2*R*C*B)*(Real.exp (-2)*Ξ)^N :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one hr₀ hr₁ (Nat.le_add_left N q)).trans
          (pow_le_pow_left₀ hr₀ hr _)) (by positivity)
    _ = _ := by rw [mul_pow,Real.exp_mul_natCast]; ring

/-- A Cauchy-density majorant with no singularity at the origin. It pays
simultaneously for the zeroth and the first horizontal moments. -/
theorem Gevrey.tail (hg : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hΞ : 0 < Ξ) (hΞ' : Ξ ≤ 1) (hr : ratio C d N ≤ Real.exp (-2)*Ξ)
    (hq : q ≤ N) (hN : 3 ≤ N) {ξ : ℝ} (hξ : Ξ ≤ |ξ|) :
    (1 + |ξ|)*‖hat g ξ‖ ≤ (8*R*C*B * Real.exp (-2*N)) * (1+ξ^2)⁻¹ := by
  have h (i : ℕ) (hi : i ≤ 3) := hg.tail_moment hs hR hC hB hd hΞ hΞ' hr hq (hi.trans hN) hξ
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← sq_abs ξ]
  linarith only [h 0 (by norm_num),h 1 (by norm_num),h 2 (by norm_num),h 3 le_rfl]

theorem Gevrey.tail_integral (hg : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hΞ : 0 < Ξ) (hΞ' : Ξ ≤ 1) (hr : ratio C d N ≤ Real.exp (-2)*Ξ)
    (hq : q ≤ N) (hN : 3 ≤ N) :
    (∫ ξ in {ξ : ℝ | Ξ ≤ |ξ|}, (1 + |ξ|)*‖hat g ξ‖) ≤
      8*R*C*B * Real.exp (-2*N) * π := by
  have he : MeasurableSet {ξ : ℝ | Ξ ≤ |ξ|} :=
    measurableSet_le measurable_const continuous_id.abs.measurable
  rw [← integral_indicator he]
  let F := {ξ : ℝ | Ξ ≤ |ξ|}.indicator (fun ξ => (1 + |ξ|)*‖hat g ξ‖)
  have hf : Continuous (fun ξ => (1 + |ξ|)*‖hat g ξ‖) :=
    (continuous_const.add continuous_id.abs).mul hs.continuous_hat.norm
  have hi := integrable_inv_one_add_sq.const_mul (8*R*C*B * Real.exp (-2*N))
  have hd' : ∀ ξ, F ξ ≤ (8*R*C*B * Real.exp (-2*N)) * (1+ξ^2)⁻¹ := by
    intro ξ
    by_cases hx : Ξ ≤ |ξ|
    · exact (indicator_of_mem hx _).trans_le
        (hg.tail hs hR hC hB hd hΞ hΞ' hr hq hN hx)
    · rw [show F ξ = 0 from indicator_of_notMem hx _]
      positivity
  have hF : Integrable F := hi.mono_nonneg (hf.aestronglyMeasurable.indicator he)
    (ae_of_all _ (indicator_nonneg fun _ _ => by positivity)) (ae_of_all _ hd')
  refine (integral_mono hF hi hd').trans_eq ?_
  rw [integral_const_mul,integral_univ_inv_one_add_sq]


theorem Slice.derivative (h : Slice R g) : Slice R (deriv g) := by
  exact ⟨(contDiff_infty_iff_deriv.mp h.smooth).2, by simpa using h.supp 1⟩

theorem Slice.hat_deriv (h : Slice R g) (ξ : ℝ) :
    hat (deriv g) ξ = Complex.I * ξ * hat g ξ := by
  simpa using h.moment 1 ξ

theorem Slice.integrable_fourier (h : Slice R g) : Integrable (𝓕 g) := by
  let A := (∫ v, ‖g v‖) + (4 * π^2)⁻¹ * ∫ v, ‖iteratedDeriv 2 g v‖
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h.integrable
  refine (integrable_inv_one_add_sq.const_mul A).mono' hc.aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact Real.one_add_sq_mul_norm_fourier_le (h.smooth.of_le (by simp)) (fun n _ => h.int n) ξ

theorem Slice.integrable_hat (h : Slice R g) : Integrable (hat g) :=
  (h.integrable_fourier.comp_div Real.two_pi_pos.ne').smul (2*π : ℝ)⁻¹

def wave (x ξ : ℝ) := Complex.exp (Complex.I * ξ * x)

@[simp] theorem norm_wave (x ξ : ℝ) : ‖wave x ξ‖ = 1 := by
  unfold wave
  rw [mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal]

theorem wave_int {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun ξ => wave x ξ * f ξ) := by
  have hc : Continuous (wave x) := by unfold wave; fun_prop
  exact hf.norm.mono' (hc.aestronglyMeasurable.mul hf.1) (by simp)

theorem wave_deriv (x ξ : ℝ) :
    HasDerivAt (fun y => wave y ξ) (wave x ξ * (Complex.I * ξ)) x := by
  simpa [wave] using ((hasDerivAt_id' x).ofReal_comp.const_mul (Complex.I * ξ)).cexp

def synth (f : ℝ → ℂ) (x : ℝ) := ∫ ξ, wave x ξ * f ξ

/-- Angular inversion. Both sides use Lebesgue measure. -/
theorem Slice.inversion (h : Slice R g) (x : ℝ) : synth (hat g) x = g x := by
  let F := fun t : ℝ => Complex.exp ((↑(2*π*(t*x)) : ℂ)*Complex.I) * 𝓕 g t
  have he : ∫ t, F t = g x := by
    have he' := h.integrable.fourierInv_fourier_eq h.integrable_fourier
      (h.smooth.continuous.continuousAt (x := x))
    simpa only [Real.fourierInv_eq',Real.inner_apply,smul_eq_mul] using he'
  calc
    _ = ∫ ξ : ℝ, (2*π : ℝ)⁻¹ • F (ξ/(2*π)) := by
      apply integral_congr_ae
      filter_upwards with ξ
      have e : 2*π*(ξ/(2*π)*x) = ξ*x := by have := Real.pi_pos; field_simp
      simp only [F,hat,wave,e,mul_smul_comm, mul_assoc Complex.I]
      rw [Complex.ofReal_mul ξ x]
      rw [mul_comm _ Complex.I]
    _ = _ := by
      rw [integral_smul,Measure.integral_comp_div F,abs_of_pos Real.two_pi_pos,
        inv_smul_smul₀ Real.two_pi_pos.ne',he]

/-- Here χ is η(ξ/Ξ), including the scale in its argument. -/
structure Cut (Ξ : ℝ) (χ : ℝ → ℝ) : Prop where
  continuous : Continuous χ
  even : ∀ ξ, χ (-ξ) = χ ξ
  range : ∀ ξ, χ ξ ∈ Icc (0:ℝ) 1
  plateau : ∀ ξ, |ξ| ≤ Ξ → χ ξ = 1
  outside : ∀ ξ, 2*Ξ ≤ |ξ| → χ ξ = 0

variable {χ : ℝ → ℝ}

def cutHat (χ : ℝ → ℝ) (g : ℝ → ℂ) (ξ : ℝ) := (χ ξ : ℂ) * hat g ξ

def low (χ : ℝ → ℝ) (g : ℝ → ℂ) := synth (cutHat χ g)

theorem Cut.norm_le (hχ : Cut Ξ χ) (g : ℝ → ℂ) (ξ : ℝ) :
    ‖cutHat χ g ξ‖ ≤ ‖hat g ξ‖ := by
  rw [cutHat,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hχ.range ξ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.range ξ).2

theorem cutHat_continuous (hχ : Cut Ξ χ) (hg : Slice R g) : Continuous (cutHat χ g) :=
  hχ.continuous.ofReal.mul hg.continuous_hat

theorem cutHat_int (hχ : Cut Ξ χ) (hg : Slice R g) : Integrable (cutHat χ g) :=
  hg.integrable_hat.norm.mono' (cutHat_continuous hχ hg).aestronglyMeasurable
    (ae_of_all _ (hχ.norm_le g))

theorem low_deriv (hχ : Cut Ξ χ) (hg : Slice R g) (x : ℝ) :
    HasDerivAt (low χ g) (low χ (deriv g) x) x := by
  let F := fun x ξ => wave x ξ * cutHat χ g ξ
  let F' := fun x ξ => wave x ξ * cutHat χ (deriv g) ξ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := univ) univ_mem (Eventually.of_forall fun y =>
      (wave_int (cutHat_int hχ hg) y).1) (wave_int (cutHat_int hχ hg) x)
    (wave_int (cutHat_int hχ hg.derivative) x).1 ?_
    (cutHat_int hχ hg.derivative).norm ?_).2
  · filter_upwards with ξ
    intro y _
    simp [F']
  · filter_upwards with ξ
    intro y _
    convert (wave_deriv y ξ).mul_const (cutHat χ g ξ) using 1
    simp only [F',cutHat,hg.hat_deriv]
    ring

/-- The same tail pays for the value and the derivative of each horizontal projection. -/
theorem Gevrey.projection_error (hg : Gevrey C B d q g) (hs : Slice R g)
    (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hΞ : 0 < Ξ) (hΞ' : Ξ ≤ 1) (hr : ratio C d N ≤ Real.exp (-2)*Ξ)
    (hq : q ≤ N) (hN : 3 ≤ N) (hχ : Cut Ξ χ) (x : ℝ) :
    ‖g x - low χ g x‖ ≤ 8*R*C*B*Real.exp (-2*N)*π ∧
    ‖deriv g x - deriv (low χ g) x‖ ≤ 8*R*C*B*Real.exp (-2*N)*π := by
  have aux {f : ℝ → ℂ} (hf : Slice R f)
      (hj : ∀ ξ, ‖hat f ξ‖ ≤ (1 + |ξ|)*‖hat g ξ‖) :
      ‖f x - low χ f x‖ ≤ 8*R*C*B*Real.exp (-2*N)*π := by
    rw [← hf.inversion x,low,synth,synth,
      ← integral_sub (wave_int hf.integrable_hat _) (wave_int (cutHat_int hχ hf) _)]
    refine (norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.const_mul (8*R*C*B * Real.exp (-2*N))) ?_).trans_eq ?_
    · filter_upwards with ξ
      rw [← mul_sub,norm_mul,norm_wave,one_mul,cutHat,← one_sub_mul]
      by_cases hx : Ξ ≤ |ξ|
      · rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (hχ.range ξ).2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ.range ξ).1)).trans
          ((hj ξ).trans (hg.tail hs hR hC hB hd hΞ hΞ' hr hq hN hx))
      · rw [hχ.plateau ξ (le_of_not_ge hx),Complex.ofReal_one,sub_self,zero_mul,norm_zero]
        positivity
    · rw [integral_const_mul,integral_univ_inv_one_add_sq]
  rw [(low_deriv hχ hs x).deriv]
  constructor
  · exact aux hs fun ξ => le_mul_of_one_le_left (norm_nonneg _) (by simp)
  · exact aux hs.derivative fun ξ => by
      rw [hs.hat_deriv,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)


/-- A Taylor polynomial with m terms (degree at most m-1). -/
def series (m : ℕ) (a : ℕ → ℂ) (z : ℂ) :=
  ∑ q ∈ Finset.range m, (z^q / (Nat.factorial q : ℂ)) * a q

theorem series_deriv (m : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    HasDerivAt (series (m+1) a) (series m (fun q => a (q+1)) z) z := by
  have he : series (m+1) a = fun t =>
      (∑ q ∈ Finset.range m, t^(q+1) / (Nat.factorial (q+1) : ℂ) * a (q+1)) + a 0 := by
    funext t
    simp [series, Finset.sum_range_succ']
  rw [he,series]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun q _ => ?_)
  convert ((hasDerivAt_pow (q+1) z).div_const (Nat.factorial (q+1) : ℂ)).mul_const
    (a (q+1)) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  have hz : ((q+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  field_simp

theorem series_le {m : ℕ} {a : ℕ → ℂ} {z : ℂ} {A : ℝ}
    (hz : ‖z‖ ≤ 2) (hA : 0 ≤ A) (ha : ∀ q < m, ‖a q‖ ≤ A) :
    ‖series m a z‖ ≤ Real.exp 2 * A := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Finset.range m, ((2:ℝ)^q / (Nat.factorial q : ℝ))*A := by
      apply Finset.sum_le_sum
      intro q hq
      rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
      gcongr
      exact ha _ (Finset.mem_range.mp hq)
    _ ≤ Real.exp 2*A := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by norm_num) _) hA

theorem series_sub (m : ℕ) (a b : ℕ → ℂ) (z : ℂ) :
    series m a z - series m b z = series m (fun q => a q-b q) z := by
  simp only [series,mul_sub,Finset.sum_sub_distrib]

abbrev Jets := ℕ → ℝ → ℂ

/-- All horizontal slices needed at a single time. -/
structure Data (C B d R : ℝ) (N : ℕ) (G : Jets) : Prop where
  pos : 0 < R
  C_nonneg : 0 ≤ C
  B_nonneg : 0 ≤ B
  d_pos : 0 < d
  size : 3 ≤ N
  slice : ∀ q ≤ N, Slice R (G q)
  gevrey : ∀ q ≤ N, Gevrey C B d q (G q)

/-- The small-scale restrictions of the Fourier projection. -/
structure Scales (C d Ξ : ℝ) (N : ℕ) : Prop where
  pos : 0 < Ξ
  le : 2 * Ξ ≤ 1
  small : ratio C d N ≤ Real.exp (-2)*Ξ

theorem Scales.ratio_le (h : Scales C d Ξ N) : ratio C d N ≤ 1 :=
  h.small.trans ((mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [h.le])).trans
    (Real.exp_le_one_iff.mpr (by norm_num)))

def sharpHat (N : ℕ) (χ : ℝ → ℝ) (G : Jets) (ξ : ℝ) :=
  series (N+1) (fun q => cutHat χ (G q) ξ)

def sharp (N : ℕ) (χ : ℝ → ℝ) (G : Jets) (x : ℝ) :=
  series (N+1) (fun q => low χ (G q) x)

variable {G : Jets}

theorem sharpHat_deriv (N : ℕ) (χ : ℝ → ℝ) (G : Jets) (ξ : ℝ) (z : ℂ) :
    deriv (sharpHat N χ G ξ) z =
      series N (fun q => cutHat χ (G (q+1)) ξ) z :=
  (series_deriv N _ z).deriv

theorem sharp_deriv (N : ℕ) (χ : ℝ → ℝ) (G : Jets) (x : ℝ) (z : ℂ) :
    deriv (sharp N χ G x) z =
      series N (fun q => low χ (G (q+1)) x) z :=
  (series_deriv N _ z).deriv

theorem sharp_dx (hG : Data C B d R N G) (hχ : Cut Ξ χ) (x : ℝ) (z : ℂ) :
    deriv (fun v => sharp N χ G v z) x =
      series (N+1) (fun q => deriv (low χ (G q)) x) z := by
  unfold sharp series
  refine HasDerivAt.deriv (HasDerivAt.fun_sum fun q hq => ?_)
  have hh := low_deriv hχ (hG.slice q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) x
  exact hh.differentiableAt.hasDerivAt.const_mul _

theorem outside (hχ : Cut Ξ χ) {ξ : ℝ} (hξ : 2*Ξ ≤ |ξ|) (N : ℕ) (G : Jets) (z : ℂ) :
    sharpHat N χ G ξ z = 0 ∧ deriv (sharpHat N χ G ξ) z = 0 := by
  rw [sharpHat_deriv]
  simp [sharpHat,series,cutHat,hχ.outside ξ hξ]

/-- A power of N² in this bound is harmless as N ≤ 10 Q^C. -/
def coefficient (R C B d : ℝ) (N : ℕ) := Real.exp 2 * (2*R*C*B * ratio C d N)

theorem Data.coefficient_bounds (hG : Data C B d R N G) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) (ξ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖(ξ:ℂ) * sharpHat N χ G ξ z‖ ≤ coefficient R C B d N ∧
    ‖deriv (sharpHat N χ G ξ) z‖ ≤ coefficient R C B d N := by
  have hR := hG.pos
  have hC := hG.C_nonneg
  have hB := hG.B_nonneg
  have hr := ratio_nonneg hC hG.d_pos N
  have hM : 0 ≤ 2*R*C*B*ratio C d N := by positivity
  have aux (q n : ℕ) (hq : q ≤ N) (hqn : 0 < q+n) (hqn' : q+n ≤ 2*N) :
      |ξ|^n * ‖cutHat χ (G q) ξ‖ ≤ 2*R*C*B * ratio C d N := by
    refine (mul_le_mul_of_nonneg_left (hχ.norm_le _ _) (by positivity : 0 ≤ |ξ|^n)).trans ?_
    exact ((hG.gevrey q hq).moment_le (hG.slice q hq) hR hC hB hG.d_pos hqn' ξ).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one hr hs.ratio_le hqn.ne') (by positivity))
  have hN := hG.size
  constructor
  · have he : (ξ:ℂ) * sharpHat N χ G ξ z =
        series (N+1) (fun q => (ξ:ℂ) * cutHat χ (G q) ξ) z := by
      simp only [sharpHat, series, Finset.mul_sum, mul_left_comm (ξ:ℂ)]
    rw [he]
    refine series_le hz hM fun q hq => ?_
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,pow_one] using
      aux q 1 (by omega) (by omega) (by omega)
  · rw [sharpHat_deriv]
    refine series_le hz hM fun q hq => ?_
    simpa only [pow_zero,one_mul] using aux (q+1) 0 (by omega) (by omega) (by omega)

/-- Gradient error from the multiplier alone. The input sums are the
horizontal and vertical derivatives of the unprojected Taylor polynomial. -/
theorem Data.gradient_error (hG : Data C B d R N G) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) (x : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖series (N+1) (fun q => deriv (G q) x) z -
      deriv (fun v => sharp N χ G v z) x‖ ≤
      Real.exp 2 * (8*R*C*B * Real.exp (-2*N)*π) ∧
    ‖series N (fun q => G (q+1) x) z - deriv (sharp N χ G x) z‖ ≤
      Real.exp 2 * (8*R*C*B * Real.exp (-2*N)*π) := by
  have hR := hG.pos
  have hC := hG.C_nonneg
  have hB := hG.B_nonneg
  have aux (q : ℕ) (hq : q ≤ N) :=
    (hG.gevrey q hq).projection_error (hG.slice q hq) hR hC hB hG.d_pos hs.pos
      (by linarith [hs.le]) hs.small hq hG.size hχ x
  rw [sharp_dx hG hχ,sharp_deriv,series_sub,series_sub]
  exact ⟨series_le hz (by positivity) fun q hq => (aux q (by omega)).2,
    series_le hz (by positivity) fun q hq => (aux (q+1) (by omega)).1⟩


open scoped ComplexConjugate

theorem hat_conj (hg : ∀ x, conj (g x) = g x) (ξ : ℝ) :
    conj (hat g ξ) = hat g (-ξ) := by
  rw [hat_eq,hat_eq,Complex.real_smul,Complex.real_smul,map_mul,
    Complex.conj_ofReal,← integral_conj]
  simp only [map_mul,← Complex.exp_conj,map_neg,Complex.conj_ofReal,Complex.conj_I,
    neg_neg,hg,Complex.ofReal_neg,mul_neg,neg_mul]

theorem low_real (hg : ∀ x, conj (g x) = g x) (hχ : Cut Ξ χ) (x : ℝ) :
    conj (low χ g x) = low χ g x := by
  rw [low,synth,← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [wave,cutHat,map_mul,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,mul_neg,neg_mul,hat_conj hg,hχ.even]

theorem low_parity {c : ℂ} (hg : ∀ x, g (-x) = c * g x) (hχ : Cut Ξ χ) (x : ℝ) :
    low χ g (-x) = c * low χ g x := by
  have he (ξ : ℝ) : hat g (-ξ) = c * hat g ξ := by
    rw [hat_eq,hat_eq,mul_smul_comm,← integral_const_mul]
    conv_lhs => rw [← integral_neg_eq_self]
    apply congrArg (fun z : ℂ => (2*π : ℝ)⁻¹ • z)
    apply integral_congr_ae
    filter_upwards with t
    simp only [Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,hg]
    ring
  unfold low synth
  rw [← integral_const_mul]
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [wave,cutHat,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,he,hχ.even]
  ring

theorem sharp_real_even (hχ : Cut Ξ χ)
    (hr : ∀ q ≤ N, ∀ x, conj (G q x) = G q x)
    (hp : ∀ q ≤ N, ∀ x, G q (-x) = (-1:ℂ)^q * G q x) (x y : ℝ) :
    conj (sharp N χ G x y) = sharp N χ G x y ∧
    sharp N χ G (-x) (-y) = sharp N χ G x y := by
  unfold sharp series
  constructor
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro q hq
    simp [low_real (hr q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) hχ]
  · apply Finset.sum_congr rfl
    intro q hq
    dsimp only
    rw [low_parity (hp q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) hχ,
      neg_pow]
    rw [show ∀ a b c d : ℂ, a*b/c*(a*d) = (a*a)*(b/c*d) from fun _ _ _ _ => by ring,
      ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

/-- Fourier synthesis of the actual projected Taylor polynomial. -/
theorem sharp_synth (hG : Data C B d R N G) (hχ : Cut Ξ χ) (x : ℝ) (z : ℂ) :
    sharp N χ G x z = synth (fun ξ => sharpHat N χ G ξ z) x := by
  unfold sharp sharpHat series low synth
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  · intro q hq
    simp only [mul_left_comm (wave x _) (z^q / _)]
    exact (wave_int (cutHat_int hχ (hG.slice q (Nat.le_of_lt_succ
      (Finset.mem_range.mp hq)))) x).const_mul _

section Parameters

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  {F : P → Jets}

/-- At fixed scale, the data and time are included in the parameter. Only
continuity for each spatial evaluation and a common support are needed. -/
structure Family (C B d R : ℝ) (N : ℕ) (F : P → Jets) : Prop where
  data : ∀ p, Data C B d R N (F p)
  cont : ∀ q ≤ N, ∀ x, Continuous (fun p => F p q x)

theorem Family.joint_hat (hF : Family C B d R N F) (hq : q ≤ N) :
    Continuous fun p : P × ℝ => hat (F p.1 q) p.2 := by
  let A := C*B*(C/d)^q * (Nat.factorial q : ℝ)^2
  let L := (Icc (-(2*R)) (2*R)).indicator (fun _ => A)
  have hL : Integrable L :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hbound (p : P) (x : ℝ) : ‖F p q x‖ ≤ L x := by
    by_cases hx : x ∈ Icc (-(2*R)) (2*R)
    · rw [show L x = A from indicator_of_mem hx _]
      simpa [A] using (hF.data p).gevrey q hq 0 x
    · have hz : F p q x = 0 := by
        by_contra hn
        exact hx (((hF.data p).slice q hq).support hn)
      simp [L,hx,hz]
  simp_rw [hat_eq]
  let k := fun (p : P × ℝ) (x : ℝ) => Complex.exp (-Complex.I * p.2 * x) * F p.1 q x
  refine Continuous.const_smul (g := fun p => ∫ x, k p x) ?_ (2*π : ℝ)⁻¹
  refine continuous_of_dominated (F := k) ?_ ?_ hL ?_
  · intro p
    have he : Continuous (fun x : ℝ => Complex.exp (-Complex.I * p.2 * x)) := by fun_prop
    exact (he.mul ((hF.data p.1).slice q hq).smooth.continuous).aestronglyMeasurable
  · intro p
    filter_upwards with x
    unfold k
    rw [norm_mul, show -Complex.I * (p.2:ℂ) * x = - (Complex.I * p.2 * x) by ring,
      Complex.norm_exp, show (-(Complex.I * (p.2:ℂ)*x)).re = 0 by simp,Real.exp_zero,one_mul]
    exact hbound p.1 x
  · filter_upwards with x
    have he : Continuous (fun p : P × ℝ => Complex.exp (-Complex.I * p.2 * x)) := by fun_prop
    exact he.mul ((hF.cont q hq x).comp continuous_fst)

variable {Y : Type*} [TopologicalSpace Y] {z : Y → ℂ}

set_option maxHeartbeats 900000 in
theorem Family.joint (hF : Family C B d R N F) (hχ : Cut Ξ χ) (hz : Continuous z) :
    Continuous (fun p : P × Y × ℝ => (p.2.2:ℂ) * sharpHat N χ (F p.1) p.2.2 (z p.2.1)) ∧
    Continuous (fun p : P × Y × ℝ => deriv (sharpHat N χ (F p.1) p.2.2) (z p.2.1)) := by
  have hp : Continuous fun p : P × Y × ℝ => (p.1,p.2.2) :=
    continuous_fst.prodMk continuous_snd.snd
  have hx : Continuous fun p : P × Y × ℝ => p.2.2 := continuous_snd.snd
  have hy : Continuous fun p : P × Y × ℝ => z p.2.1 := hz.comp continuous_snd.fst
  have hc (j : ℕ) (hj : j ≤ N) :
      Continuous (fun p : P × Y × ℝ => cutHat χ (F p.1 j) p.2.2) := by
    have ht := (hF.joint_hat (q := j) hj).comp hp
    have hcat := (hχ.continuous.comp hx).ofReal.mul ht
    exact hcat.congr (by intro p; rfl)
  constructor
  · unfold sharpHat series
    refine hx.ofReal.mul (continuous_finsetSum _ fun j hj => ?_)
    exact ((hy.pow j).div_const (Nat.factorial j : ℂ)).mul
      (hc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  · simp_rw [sharpHat_deriv,series]
    refine continuous_finsetSum _ fun j hj => ?_
    exact ((hy.pow j).div_const (Nat.factorial j : ℂ)).mul (hc (j+1) (Finset.mem_range.mp hj))

variable {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
  [FirstCountableTopology X] [FirstCountableTopology I] {U : X × I → Jets}

set_option maxHeartbeats 900000 in
/-- An input to `ClockCoefficients` and hence to the common-time
continuity proof and the matched-time T₆ estimates. -/
def Family.input (hU : Family C B d R N U) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) (hz : Continuous z) (hz' : ∀ y, ‖z y‖ ≤ 2) (α : ℝ) (vertical : Bool) :
    ClockCoefficients.Input X I Y α Ξ (coefficient R C B d N) 0 where
  F p y ξ := if vertical then deriv (sharpHat N χ (U p) ξ) (z y)
    else ξ * sharpHat N χ (U p) ξ (z y)
  G _ _ _ := 0
  jointF := by
    have hc := hU.joint hχ hz
    have hh : Continuous (fun p : (X × I) × Y × ClockCoefficients.NZ =>
        (p.1, p.2.1, p.2.2.val)) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.subtypeVal)
    have ha := hc.1.comp hh
    have hb := hc.2.comp hh
    cases vertical
    · simpa only [Function.comp_def, Bool.false_eq_true, ↓reduceIte] using ha
    · simpa only [Function.comp_def, ↓reduceIte] using hb
  jointG := continuous_const
  cutoff_nonneg := hs.pos.le
  cutoff := hs.le
  support p y ξ h := by
    obtain ⟨ha,hb⟩ := outside hχ h N (U p) (z y)
    simp [ha,hb]
  first p y ξ := by
    obtain ⟨ha,hb⟩ := (hU.data p).coefficient_bounds hs hχ ξ (hz' y)
    cases vertical
    · exact ha
    · exact hb
  second _ _ _ _ := by simp
  nonneg := le_rfl

end Parameters

/-- The Taylor data of an actual real potential, sampled at height zero. -/
def jets (φ : ℝ → ℝ → ℝ) (q : ℕ) (x : ℝ) : ℂ := Complex.ofReal (iteratedDeriv q (φ x) (0:ℝ))

theorem real_even {φ : ℝ → ℝ → ℝ} (he : ∀ x y, φ (-x) (-y) = φ x y)
    (hχ : Cut Ξ χ) (N : ℕ) (x y : ℝ) :
    conj (sharp N χ (jets φ) x y) = sharp N χ (jets φ) x y ∧
    sharp N χ (jets φ) (-x) (-y) = sharp N χ (jets φ) x y := by
  refine sharp_real_even hχ (fun _ _ _ => Complex.conj_ofReal _) ?_ x y
  intro q _ v
  have h : φ (-v) = fun y => φ v (-y) := by
    funext y
    simpa using he v (-y)
  simp [h,iteratedDeriv_comp_neg]

theorem Scales.power (hs : Scales C d Ξ N) (hC : 0 ≤ C) (hd : 0 < d)
    {n : ℕ} (hn : N ≤ n) : ratio C d N ^ n ≤ Real.exp (-2*N) := by
  rw [Real.exp_mul_natCast]
  exact (pow_le_pow_of_le_one (ratio_nonneg hC hd N) hs.ratio_le hn).trans
    (pow_le_pow_left₀ (ratio_nonneg hC hd N)
      (hs.small.trans (mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [hs.le]))) _)

/-- For each scalar gradient component one uses the Taylor polynomial of
that component. Thus the order of truncation is N for ∂X and N-1 for ∂Y. -/
theorem taylor_error {f : ℝ → ℝ} {y : ℝ} (hy : |y| ≤ 2) {n : ℕ}
    (hf : ContDiffOn ℝ ∞ f (Icc (-2) 2)) (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hs : Scales C d Ξ N) (h₀ : N ≤ n+1) (h₁ : 1+(n+1) ≤ 2*N)
    (hb : ∀ t ∈ Icc (-2:ℝ) 2,
      |iteratedDeriv (n+1) f t| ≤
        C*B*(C/d)^(1+(n+1)) * (Nat.factorial (1+(n+1)) : ℝ)^2) :
    ‖(f y : ℂ) - series (n+1) (fun q => (Complex.ofReal (iteratedDeriv q f (0:ℝ)))) y‖ ≤
      Real.exp 2 * (C*B * Real.exp (-2*N)) := by
  have hseg : uIcc 0 y ⊆ Icc (-2:ℝ) 2 := by
    exact uIcc_subset_Icc (by norm_num) (abs_le.mp hy)
  have hnorm (t : ℝ) (ht : t ∈ uIcc 0 y) :
      |iteratedDeriv (n+1) f t| ≤ C*B * Real.exp (-2*N) := by
    have hfac : (Nat.factorial (1+(n+1)) : ℝ) ≤ (2*(N:ℝ))^(1+(n+1)) := by
      exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left h₁ _)
    calc
      _ ≤ _ := hb t (hseg ht)
      _ ≤ C*B*(C/d)^(1+(n+1)) * ((2*(N:ℝ))^(1+(n+1)))^2 := by gcongr
      _ = C*B*(C/d * (2*(N:ℝ))^2)^(1+(n+1)) := by
        rw [mul_pow _ ((2*(N:ℝ))^2),pow_right_comm]
        ring
      _ ≤ _ := by
        rw [show C/d * (2*(N:ℝ))^2 = ratio C d N by unfold ratio; ring]
        exact mul_le_mul_of_nonneg_left (hs.power hC hd (by omega)) (by positivity)
  by_cases hz : 0 = y
  · subst y
    simp [series,Finset.sum_range_succ']
    positivity
  have hu := uniqueDiffOn_uIcc hz
  have he : series (n+1) (fun q => (Complex.ofReal (iteratedDeriv q f (0:ℝ)))) y =
      ↑(taylorWithinEval f n (uIcc 0 y) 0 y) := by
    rw [taylor_within_apply,Complex.ofReal_sum,series]
    apply Finset.sum_congr rfl
    intro q _
    have hc : ContDiffAt ℝ q f 0 :=
      (hf.of_le (by simp)).contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hc left_mem_uIcc,smul_eq_mul,sub_zero]
    push_cast
    ring
  obtain ⟨t,ht,ht'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    hz ((hf.mono hseg).of_le (by simp))
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,ht',sub_zero,
    abs_div,abs_mul,abs_pow,Nat.abs_cast,mul_div_assoc,mul_comm]
  exact mul_le_mul
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity)).trans
      (Real.pow_div_factorial_le_exp 2 (by norm_num) _))
    (hnorm t (Ioo_subset_Icc_self ht)) (by positivity) (by positivity)

/-- The Taylor coefficients of one component and its highest vertical
derivative bound. This couples the Taylor expansion to the same jets used
by Fourier projection. -/
structure Component (C B d : ℝ) (n : ℕ) (f : ℝ → ℝ) (a : ℕ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Icc (-2) 2)
  jet : ∀ q ≤ n, (Complex.ofReal (iteratedDeriv q f (0:ℝ))) = a q
  bound : ∀ t ∈ Icc (-2:ℝ) 2, |iteratedDeriv (n+1) f t| ≤
    C*B*(C/d)^(1+(n+1)) * (Nat.factorial (1+(n+1)) : ℝ)^2

theorem Component.error {f : ℝ → ℝ} {y : ℝ} {a : ℕ → ℂ} {n : ℕ}
    (h : Component C B d n f a) (hy : |y| ≤ 2)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hd : 0 < d)
    (hs : Scales C d Ξ N) (h₀ : N ≤ n+1) (h₁ : 1+(n+1) ≤ 2*N) :
    ‖(f y : ℂ) - series (n+1) a y‖ ≤ Real.exp 2 * (C*B * Real.exp (-2*N)) := by
  have he : series (n+1) a y =
      series (n+1) (fun q => (Complex.ofReal (iteratedDeriv q f (0:ℝ)))) y := by
    apply Finset.sum_congr rfl
    intro q hq
    dsimp only
    rw [h.jet q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  rw [he]
  exact taylor_error hy h.smooth hC hB hd hs h₀ h₁ h.bound

/-- Complete pointwise gradient comparison. The size assumption on the
prefactor is independent of the truncation error. In the paper both B and
R are bounded by exp(M/2) and C is fixed. -/
theorem Data.velocity_error (hG : Data C B d R N G) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 2)
    {fx fy : ℝ → ℝ}
    (hx : Component C B d N fx (fun q => deriv (G q) x))
    (hv : Component C B d (N-1) fy (fun q => G (q+1) x))
    (hN : 9*M ≤ (N:ℝ))
    (hp : Real.exp 2 * (C*B + 8*R*C*B*π) ≤ Real.exp (2*M)) :
    ‖(fx y:ℂ) - deriv (fun v => sharp N χ G v y) x‖ ≤ Real.exp (-3*M) ∧
    ‖(fy y:ℂ) - deriv (sharp N χ G x) y‖ ≤ Real.exp (-3*M) := by
  have hn := hG.size
  have hh := hG.gradient_error hs hχ x (z := y) (by simpa using hy)
  have hx' := hx.error hy hG.C_nonneg hG.B_nonneg hG.d_pos hs (by omega) (by omega)
  have hv' := hv.error hy hG.C_nonneg hG.B_nonneg hG.d_pos hs (by omega) (by omega)
  rw [show N-1+1 = N by omega] at hv'
  have hb : Real.exp 2 * (C*B * Real.exp (-2*N)) +
      Real.exp 2 * (8*R*C*B * Real.exp (-2*N)*π) ≤ Real.exp (-3*M) := by
    calc
      _ = Real.exp 2 * (C*B + 8*R*C*B*π) * Real.exp (-2*N) := by ring
      _ ≤ Real.exp (2*M) * Real.exp (-2*N) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by simpa [dist_eq_norm] using dist_triangle a b c
  exact ⟨(tri _ _ _).trans ((add_le_add hx' hh.1).trans hb),
    (tri _ _ _).trans ((add_le_add hv' hh.2).trans hb)⟩


section Potential

open Partials
variable {φ : Field}

/-- A smooth extension of the real compactly cut-off potential in `st:gev`.
Only the strip |Y| ≤ 2 is tested for support, parity and numerical estimates.
A further cutoff outside this strip has no effect on the construction. -/
structure Potential (C B d R : ℝ) (φ : Field) : Prop where
  smooth : ContDiff ℝ ∞ φ
  support : ∀ x y : ℝ, 2*R ≤ |x| → |y| ≤ 2 → φ (x,y) = 0
  bound : ∀ i j : ℕ, ∀ x y : ℝ, |y| ≤ 2 →
    |mixed i j φ (x,y)| ≤ C*B*(C/d)^(i+j) * (Nat.factorial (i+j) : ℝ)^2

theorem vertical_mixed (h : ContDiff ℝ ∞ φ) (i j n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun t => mixed i j φ (x,t)) y = mixed i (j+n) φ (x,y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have he := (hasDerivAt_coord_one (smooth_mixed h i (j+n)) (x,y)).deriv
    rw [coord_second_mixed h] at he
    exact he

abbrev evalJets (φ : Field) : Jets := jets (fun x y => φ (x,y))

theorem jet_mixed (h : ContDiff ℝ ∞ φ) (n q : ℕ) (x : ℝ) :
    iteratedDeriv n (evalJets φ q) x = Complex.ofReal (mixed n q φ (x,0)) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedDeriv_zero]
    have hv := vertical_mixed h 0 0 q x 0
    rw [Nat.zero_add] at hv
    exact congrArg Complex.ofReal hv
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have he := (hasDerivAt_coord_zero (smooth_mixed h n q) (x,0)).ofReal_comp.deriv
    rw [coord_first_mixed] at he
    exact he

theorem Potential.slice (h : Potential C B d R φ) (q : ℕ) : Slice R (evalJets φ q) := by
  constructor
  · have he : evalJets φ q = (fun x => Complex.ofReal (mixed 0 q φ (x,0))) :=
      funext fun x => by simpa using jet_mixed h.smooth 0 q x
    rw [he]
    exact Complex.ofRealCLM.contDiff.comp
      ((smooth_mixed h.smooth 0 q).comp (contDiff_id.prodMk contDiff_const))
  · intro x hx
    by_contra hn
    have hx' : 2*R ≤ |x| := (not_le.mp (fun h => hn (abs_le.mp h))).le
    have he : (fun y => φ (x,y)) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := by
      filter_upwards [Icc_mem_nhds (show (-2:ℝ) < 0 by norm_num) (show (0:ℝ) < 2 by norm_num)]
        with y hy
      exact h.support x y hx' (abs_le.mpr hy)
    apply hx
    change Complex.ofReal (iteratedDeriv q (fun y => φ (x,y)) (0:ℝ)) = 0
    simp [he.iteratedDeriv_eq]

theorem Potential.data (h : Potential C B d R φ) (hR : 0 < R) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hd : 0 < d) (hN : 3 ≤ N) : Data C B d R N (evalJets φ) := by
  refine ⟨hR,hC,hB,hd,hN,fun q _ => h.slice q,?_⟩
  intro q _ n x
  rw [jet_mixed h.smooth,Complex.norm_real,Real.norm_eq_abs,Nat.add_comm q n]
  exact h.bound n q x 0 (by simp)

theorem Potential.component_x (h : Potential C B d R φ) (x : ℝ) (n : ℕ) :
    Component C B d n (fun y => mixed 1 0 φ (x,y)) (fun q => deriv (evalJets φ q) x) := by
  constructor
  · exact ((smooth_mixed h.smooth 1 0).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  · intro q _
    rw [vertical_mixed h.smooth,Nat.zero_add]
    simpa [iteratedDeriv_one] using (jet_mixed h.smooth 1 q x).symm
  · intro y hy
    rw [vertical_mixed h.smooth,Nat.zero_add]
    exact h.bound 1 (n+1) x y (abs_le.mpr hy)

theorem Potential.component_y (h : Potential C B d R φ) (x : ℝ) (n : ℕ) :
    Component C B d n (fun y => mixed 0 1 φ (x,y)) (fun q => evalJets φ (q+1) x) := by
  constructor
  · exact ((smooth_mixed h.smooth 0 1).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  · intro q _
    rw [vertical_mixed h.smooth,Nat.add_comm 1 q]
    simpa using (jet_mixed h.smooth 0 (q+1) x).symm
  · intro y hy
    rw [vertical_mixed h.smooth]
    simpa only [Nat.zero_add] using h.bound 0 (1+(n+1)) x y (abs_le.mpr hy)

/-- Lemma 5.4(a), in Cartesian components of J∇. Both the horizontal
Fourier truncation and the vertical Taylor truncation act on φ. -/
theorem Potential.velocity_error (h : Potential C B d R φ) (hR : 0 < R) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hd : 0 < d) (hN : 3 ≤ N) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 2)
    (hM : 9*M ≤ (N:ℝ))
    (hp : Real.exp 2 * (C*B + 8*R*C*B*π) ≤ Real.exp (2*M)) :
    ‖(mixed 1 0 φ (x,y):ℂ) -
        deriv (fun v => sharp N χ (evalJets φ) v y) x‖ ≤ Real.exp (-3*M) ∧
    ‖(mixed 0 1 φ (x,y):ℂ) -
        deriv (fun v : ℝ => sharp N χ (evalJets φ) x v) y‖ ≤ Real.exp (-3*M) := by
  have hv := (h.data hR hC hB hd hN).velocity_error hs hχ x hy
    (h.component_x x N) (h.component_y x (N-1)) hM hp
  have he : deriv (fun v : ℝ => sharp N χ (evalJets φ) x v) y =
      deriv (sharp N χ (evalJets φ) x) y := by
    have ha := series_deriv N (fun q => low χ (evalJets φ q) x) (y:ℂ)
    exact ha.comp_ofReal.deriv.trans ha.deriv.symm
  rw [he]
  exact hv

end Potential

section Envelope

/-- A single majorant for all positive scales. It has the same logarithmic
cost as splitting the minimum in the proof of `st:ext`. -/
def taper (a b : ℝ) := (Icc (-b) b).indicator (fun k => (a + |k|)⁻¹)

theorem taper_int {a : ℝ} (ha : 0 < a) (b : ℝ) : Integrable (taper a b) := by
  have hc : Continuous (fun k : ℝ => (a + |k|)⁻¹) :=
    ((continuous_const (y:=a)).add continuous_id.abs).inv₀ (fun k =>
      (add_pos_of_pos_of_nonneg ha (abs_nonneg k)).ne')
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

theorem taper_nonneg {a : ℝ} (ha : 0 < a) (b k : ℝ) : 0 ≤ taper a b k :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem taper_mass {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ k, taper a b k) = 2 * Real.log ((a+b)/a) := by
  let f := (Iic b).indicator (fun k => (a+k)⁻¹)
  have he : taper a b = fun k => f |k| := by
    funext k
    by_cases hk : |k| ≤ b
    · rw [taper,indicator_of_mem (show k ∈ Icc (-b) b from abs_le.mp hk)]
      unfold f
      rw [indicator_of_mem (show |k| ∈ Iic b from hk)]
    · rw [taper,indicator_of_notMem (show k ∉ Icc (-b) b from mt abs_le.mpr hk)]
      unfold f
      rw [indicator_of_notMem (show |k| ∉ Iic b from hk)]
  rw [he,integral_comp_abs (f := f)]
  unfold f
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_add_left (fun t => t⁻¹) a,
    add_zero,integral_inv_of_pos ha (by positivity)]

variable {L : ℝ}

theorem taper_mass_bound (hL : 0 ≤ L) (hΞ : 0 < Ξ) :
    (∫ k, taper (2*Ξ*Real.exp (-L)) (2*Ξ*Real.exp L) k) ≤ 2*(1+2*L) := by
  rw [taper_mass (by positivity) (by positivity),add_div,div_self (by positivity),
    mul_div_mul_left _ _ (by positivity),← Real.exp_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, show L - -L = 2*L by ring]
  have h₁ := Real.one_le_exp_iff.mpr (show 0 ≤ 2*L by positivity)
  have h₂ := Real.add_one_le_exp 1
  nlinarith

theorem taper_bound {l k : ℝ} (hΞ : 0 < Ξ) (hl : Real.exp (-L) ≤ l)
    (hu : l ≤ Real.exp L) (hk : |l*k| ≤ 2*Ξ) :
    l ≤ 4*Ξ*taper (2*Ξ*Real.exp (-L)) (2*Ξ*Real.exp L) k := by
  have h : 0 < l := (Real.exp_pos _).trans_le hl
  rw [abs_mul,abs_of_pos h] at hk
  have hku : |k| ≤ 2*Ξ*Real.exp L := by
    calc
      _ = Real.exp (-L) * |k| * Real.exp L := by
        rw [mul_right_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hk) (Real.exp_pos _).le
  rw [taper,indicator_of_mem (show k ∈ Icc _ _ from abs_le.mp hku),
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h₁ : l*(2*Ξ*Real.exp (-L)) ≤ 2*Ξ := by
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*Ξ*Real.exp (-L))).trans
    rw [← mul_assoc,mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [mul_add]
  linarith

/-- All-time estimate with an arbitrary (even uncountable) supremum over
data, times and heights. The loss is linear in the *logarithm* of the
largest dilation, not in the dilation. -/
theorem dilation_bound {P : Type*} [Nonempty P] (a : P → ℝ) (W : P → ℝ → ℝ)
    (hΞ : 0 < Ξ) (hL : 0 ≤ L) (ha : ∀ p, Real.exp (-L) ≤ a p)
    (hb : ∀ p, a p ≤ Real.exp L) (hc : ∀ p, Continuous (W p))
    (h₀ : ∀ p ξ, 0 ≤ W p ξ) (hM : 0 ≤ M) (h₁ : ∀ p ξ, W p ξ ≤ M)
    (ho : ∀ p ξ, 2*Ξ ≤ |ξ| → W p ξ = 0) :
    Integrable (fun k => ⨆ p, a p * W p (a p*k)) ∧
    (∫ k, ⨆ p, a p * W p (a p*k)) ≤ 8*Ξ*M*(1+2*L) := by
  have ha₀ (p : P) := (Real.exp_pos _).trans_le (ha p)
  have ht := taper_int (show 0 < 2*Ξ*Real.exp (-L) by positivity) (2*Ξ*Real.exp L)
  have hh (p : P) (k : ℝ) : a p * W p (a p*k) ≤
      4*Ξ*M*taper (2*Ξ*Real.exp (-L)) (2*Ξ*Real.exp L) k := by
    by_cases hk : 2*Ξ ≤ |a p*k|
    · rw [ho p _ hk,mul_zero]
      exact mul_nonneg (by positivity) (taper_nonneg (by positivity) _ _)
    · rw [mul_right_comm _ M]
      exact mul_le_mul (taper_bound hΞ (ha p) (hb p) (le_of_not_ge hk)) (h₁ p _)
        (h₀ p _) (mul_nonneg (by positivity) (taper_nonneg (by positivity) _ _))
  obtain ⟨hI,hJ⟩ := TimeWeight.integrable_sup_of_majorant
    (fun p k => a p * W p (a p*k)) (ht.const_mul (4*Ξ*M))
    (fun p => (continuous_const.mul ((hc p).comp (continuous_const.mul continuous_id))).continuousOn)
    (fun p _ _ => mul_nonneg (ha₀ p).le (h₀ p _)) (fun p k _ => hh p k)
  refine ⟨hI,hJ.trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (taper_mass_bound hL hΞ) (by positivity : 0 ≤ 4*Ξ*M)).trans_eq
    (by ring)

theorem Data.continuous_coeff (hG : Data C B d R N G) (hχ : Cut Ξ χ) (z : ℂ) :
    Continuous fun ξ : ℝ => ‖(ξ:ℂ)*sharpHat N χ G ξ z‖ + ‖deriv (sharpHat N χ G ξ) z‖ := by
  have hv : Continuous (fun ξ => deriv (sharpHat N χ G ξ) z) := by
    simp_rw [sharpHat_deriv,series]
    exact continuous_finsetSum _ fun j hj =>
      continuous_const.mul (cutHat_continuous hχ (hG.slice _ (Finset.mem_range.mp hj)))
  have hh : Continuous (fun ξ => sharpHat N χ G ξ z) := by
    unfold sharpHat series
    exact continuous_finsetSum _ fun j hj =>
      continuous_const.mul (cutHat_continuous hχ
        (hG.slice j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  have hc : Continuous (fun ξ : ℝ => (ξ:ℂ)) := continuous_id.ofReal
  exact (hc.mul hh).norm.add hv.norm

/-- The quantity before frequency integration in 5.4(b). -/
def size (N : ℕ) (χ : ℝ → ℝ) (G : Jets) (z : ℂ) (ξ : ℝ) :=
  ‖(ξ:ℂ)*sharpHat N χ G ξ z‖ + ‖deriv (sharpHat N χ G ξ) z‖

/-- The actual ψ₀ for the full physical-time interval. The product index
can include a compact family of admissible data as well as all |Y| ≤ 2. -/
theorem psi₀ {I Y : Type*} [Nonempty I] [Nonempty Y] (a : I → ℝ)
    {F : I → Jets} (hF : ∀ t, Data C B d R N (F t)) (z : Y → ℂ)
    (hz : ∀ y, ‖z y‖ ≤ 2) (hs : Scales C d Ξ N) (hχ : Cut Ξ χ)
    (hL : 0 ≤ L) (ha : ∀ t, Real.exp (-L) ≤ a t)
    (hb : ∀ t, a t ≤ Real.exp L) :
    Integrable (fun k => ⨆ p : I × Y, a p.1 * size N χ (F p.1) (z p.2) (a p.1*k)) ∧
    (∫ k, ⨆ p : I × Y, a p.1 * size N χ (F p.1) (z p.2) (a p.1*k)) ≤
      8*Ξ*(2*coefficient R C B d N)*(1+2*L) := by
  obtain ⟨t⟩ := ‹Nonempty I›
  have hR := (hF t).pos
  have hC := (hF t).C_nonneg
  have hB := (hF t).B_nonneg
  have hr := ratio_nonneg hC (hF t).d_pos N
  refine dilation_bound (fun p : I × Y => a p.1) (fun p => size N χ (F p.1) (z p.2))
    hs.pos hL (fun p => ha p.1) (fun p => hb p.1)
    (fun p => (hF p.1).continuous_coeff hχ (z p.2))
    (fun p ξ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by unfold coefficient; positivity) ?_ ?_
  · intro p ξ
    obtain ⟨hx,hy⟩ := (hF p.1).coefficient_bounds hs hχ ξ (hz p.2)
    rw [size,two_mul]
    exact add_le_add hx hy
  · intro p ξ h
    obtain ⟨hx,hy⟩ := outside hχ h N (F p.1) (z p.2)
    simp [size,hx,hy]

end Envelope


section HigherDerivatives

theorem Slice.iter (h : Slice R g) (n : ℕ) : Slice R (iteratedDeriv n g) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivative

theorem series_iter (m j : ℕ) (a : ℕ → ℂ) (y : ℝ) :
    iteratedDeriv j (fun v : ℝ => series m a v) y =
      series (m-j) (fun q => a (q+j)) y := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,funext ih,← Nat.sub_sub]
    cases h : m-j with
    | zero => simp [series]
    | succ k =>
      simpa only [Nat.add_right_comm _ 1 j,Nat.add_assoc,Nat.succ_sub_one] using
        (series_deriv k (fun q => a (q+j)) (y:ℂ)).comp_ofReal.deriv

/-- Mixed derivatives of the projected stream function in physical variables.
The formula includes derivatives above the degree of the polynomial. -/
theorem mixed_sharp (hG : Data C B d R N G) (hχ : Cut Ξ χ) (i j : ℕ) (x y : ℝ) :
    iteratedDeriv i (fun v => iteratedDeriv j (fun w : ℝ => sharp N χ G v w) y) x =
      series (N+1-j) (fun q => low χ (iteratedDeriv i (G (q+j))) x) y := by
  induction i generalizing x with
  | zero => simp only [iteratedDeriv_zero,sharp,series_iter]
  | succ i ih =>
    rw [iteratedDeriv_succ,funext ih]
    unfold series
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun q hq => ?_)
    have hj := Finset.mem_range.mp hq
    dsimp only
    rw [iteratedDeriv_succ]
    exact (low_deriv hχ ((hG.slice (q+j) (by omega)).iter i) x).const_mul _

theorem Data.low_iter (hG : Data C B d R N G) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) {i q : ℕ} (hq : q ≤ N) (hi : 0 < i+q) (x : ℝ) :
    ‖low χ (iteratedDeriv i (G q)) x‖ ≤ 4*Ξ*(2*R*C*B * ratio C d N) := by
  have hR := hG.pos
  have hC := hG.C_nonneg
  have hB := hG.B_nonneg
  have hr := ratio_nonneg hC hG.d_pos N
  have hN := hG.size
  have hΞ := hs.pos
  let A := 2*R*C*B * ratio C d N
  let F := (Icc (-(2*Ξ)) (2*Ξ)).indicator (fun _ => A)
  have hF : Integrable F :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  have hd (ξ : ℝ) : ‖wave x ξ * cutHat χ (iteratedDeriv i (G q)) ξ‖ ≤ F ξ := by
    rw [norm_mul,norm_wave,one_mul]
    by_cases hx : ξ ∈ Icc (-(2*Ξ)) (2*Ξ)
    · rw [show F ξ = A from indicator_of_mem hx _]
      refine (hχ.norm_le _ _).trans ?_
      rw [(hG.slice q hq).moment,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
      let n := min i 1
      have hn : 0 < q+n := by unfold n; omega
      have hqn : q+n ≤ 2*N := by unfold n; omega
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg ξ)
        ((abs_le.mpr hx).trans hs.le) (min_le_left i 1)) (norm_nonneg _)).trans ?_
      exact ((hG.gevrey q hq).moment_le (hG.slice q hq) hR hC hB hG.d_pos hqn ξ).trans
        (mul_le_mul_of_nonneg_left (pow_le_of_le_one hr hs.ratio_le hn.ne') (by positivity))
    · have hξ := le_of_not_ge (mt abs_le.mp hx)
      simp [F,hx,cutHat,hχ.outside ξ hξ]
  refine (norm_integral_le_of_norm_le hF (ae_of_all _ hd)).trans_eq ?_
  unfold F
  rw [integral_indicator_const _ measurableSet_Icc,
    volume_real_Icc_of_le (neg_le_self (by positivity)),smul_eq_mul]
  unfold A
  ring

/-- Every fixed derivative of the velocity, via differentiation of the
polynomial. The bound is uniform in the horizontal order since 2Ξ ≤ 1. -/
theorem Data.velocity_bound (hG : Data C B d R N G) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) {i j : ℕ} (hi : 0 < i+j) (x : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    ‖iteratedDeriv i (fun v => iteratedDeriv j (fun w : ℝ => sharp N χ G v w) y) x‖ ≤
      4*Ξ*coefficient R C B d N := by
  have hR := hG.pos
  have hC := hG.C_nonneg
  have hB := hG.B_nonneg
  have hr := ratio_nonneg hC hG.d_pos N
  have hΞ := hs.pos
  rw [mixed_sharp hG hχ,coefficient,mul_left_comm]
  refine series_le (by simpa using hy) (by positivity) ?_
  intro q hq
  exact hG.low_iter hs hχ (by omega) (by omega) x

end HigherDerivatives


section Choices

/-- The exact multiplier η(ξ/Ξ), η(u) = ρ(u/2), with ρ the common cutoff. -/
def window (Ξ ξ : ℝ) := GevreyBump.ρ (ξ/(2*Ξ))

theorem window_smooth (Ξ : ℝ) : ContDiff ℝ ∞ (window Ξ) :=
  GevreyBump.cutoff.smooth.comp (contDiff_id.div_const _)

theorem window_cut (hΞ : 0 < Ξ) : Cut Ξ (window Ξ) where
  continuous := (window_smooth _).continuous
  even ξ := by rw [window,neg_div,GevreyBump.even]; rfl
  range ξ := GevreyBump.range _
  plateau ξ h := by
    apply GevreyBump.cutoff.plateau
    rw [abs_div,abs_of_pos (show 0 < 2*Ξ by positivity),div_le_iff₀ (by positivity)]
    linarith
  outside ξ h := by
    apply GevreyBump.cutoff.support
    rw [abs_div,abs_of_pos (show 0 < 2*Ξ by positivity),le_div_iff₀ (by positivity)]
    linarith

/-- Exact scaling in (st:resc) for every positive dilation. -/
theorem sharp_dilate (hG : Data C B d R N G) (hχ : Cut Ξ χ)
    {a : ℝ} (ha : 0 < a) (x : ℝ) (z : ℂ) :
    sharp N χ G (x/a) z = ∫ k, wave x k * (a * sharpHat N χ G (a*k) z) := by
  rw [sharp_synth hG hχ]
  let F := fun ξ => wave (x/a) ξ * sharpHat N χ G ξ z
  calc
    _ = ∫ k, a • F (a*k) := by
      rw [integral_smul,Measure.integral_comp_mul_left F,abs_of_pos (inv_pos.mpr ha),
        smul_inv_smul₀ ha.ne']
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with k
      have e : wave (x/a) (a*k) = wave x k := by
        unfold wave
        congr 1
        push_cast
        have h : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        field_simp
      dsimp only [F]
      rw [e,Complex.real_smul,mul_left_comm]

def order (M : ℝ) := ⌊10*M⌋₊
def bandwidth (C M D : ℝ) := Real.exp 2 * 40000*C*M^3/D

theorem order_bounds (hM : 1 ≤ M) :
    3 ≤ order M ∧ 9*M ≤ (order M : ℝ) ∧ (order M : ℝ) ≤ 10*M := by
  have h := Nat.lt_floor_add_one (10*M)
  unfold order
  refine ⟨?_,by linarith,Nat.floor_le (by linarith)⟩
  exact Nat.le_floor (by norm_num; linarith)

variable {D : ℝ}

theorem scales_of_choice (hM : 1 ≤ M) (hC : 0 < C) (hD : 0 < D)
    (h : 2*bandwidth C M D ≤ 1) :
    Scales C (D/(100*M)) (bandwidth C M D) (order M) := by
  have hp := zero_lt_one.trans_le hM
  exact ⟨by unfold bandwidth; positivity,h,ratio_scale hp hD hC.le (order_bounds hM).2.2⟩

theorem pre_factor (hM : 1 ≤ M) (hC : 0 < C) (hB : 0 ≤ B)
    (h : B ≤ R) (hR : R ≤ Real.exp (M/2))
    (hc : Real.exp 2*C*(1+8*π) ≤ Real.exp M) :
    Real.exp 2 * (C*B + 8*R*C*B*π) ≤ Real.exp (2*M) := by
  have hR₀ := hB.trans h
  have hB₁ : B ≤ Real.exp (M/2) := h.trans hR
  have hB₂ := hB₁.trans (Real.exp_le_exp.mpr (show M/2 ≤ M by linarith))
  have hp : R*B ≤ Real.exp M :=
    (mul_le_mul hR hB₁ hB (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add,add_halves])
  calc
    _ = Real.exp 2 * (C*B + 8*C*(R*B)*π) := by ring
    _ ≤ Real.exp 2 * (C*Real.exp M + 8*C*Real.exp M*π) := by gcongr
    _ = (Real.exp 2*C*(1+8*π))*Real.exp M := by ring
    _ ≤ Real.exp M * Real.exp M := by gcongr
    _ = _ := by rw [← Real.exp_add,two_mul]

open Partials

/-- The projection estimate using the actual integer order, cutoff and
bandwidth from 5.4. -/
theorem Potential.velocity_error_floor {φ : Field}
    (h : Potential C B (D/(100*M)) R φ)
    (hM : 1 ≤ M) (hC : 0 < C) (hD : 0 < D) (hR : 0 < R)
    (hB : 0 ≤ B) (hb : B ≤ R) (hr : R ≤ Real.exp (M/2))
    (hc : Real.exp 2*C*(1+8*π) ≤ Real.exp M) (hΞ : 2*bandwidth C M D ≤ 1)
    (x : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    let P := sharp (order M) (window (bandwidth C M D)) (evalJets φ)
    ‖(mixed 1 0 φ (x,y):ℂ) - deriv (fun v => P v y) x‖ ≤ Real.exp (-3*M) ∧
    ‖(mixed 0 1 φ (x,y):ℂ) - deriv (fun v : ℝ => P x v) y‖ ≤ Real.exp (-3*M) := by
  have hs := scales_of_choice hM hC hD hΞ
  have hm := zero_lt_one.trans_le hM
  exact h.velocity_error hR hC.le hB (by positivity) (order_bounds hM).1 hs
    (window_cut hs.pos) x hy (order_bounds hM).2.1 (pre_factor hM hC hB hb hr hc)

/-- Extraction of the polynomial losses. For the paper, put
P = Q^1000 and A = D^(-α/2), so R_b = D P and B = R_b A. -/
theorem scale_cost (hD : 0 < D) (P A : ℝ) (hM : 1 ≤ M) :
    4*bandwidth C M D * coefficient (D*P) C (D*P*A) (D/(100*M)) N =
      128000000 * Real.exp 2 ^ 2 * C^3 * M^4 * N^2 * P^2 * A := by
  have hm := zero_lt_one.trans_le hM
  unfold bandwidth coefficient ratio
  field_simp
  ring

end Choices
end Gsqg.ExteriorSmooth
