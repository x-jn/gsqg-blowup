module

public import Gsqg.FrozenSmooth
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# Real analytic dependence of the frozen kernel in C_b

The strengthened (fr:kernels)(iv) uses a holomorphic extension in the
squared frequency on the open right half-plane. The extension takes values
in the complex Banach space of bounded continuous functions. The integral is
differentiated in that space before passing to the real restriction.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction

namespace Gsqg.FrozenKernel

variable {α p r t : ℝ} {z : ℂ}

def complexify : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℂ) :=
  Complex.ofRealCLM.compLeftContinuousBounded ℝ

def realPart : (ℝ →ᵇ ℂ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  Complex.reCLM.compLeftContinuousBounded ℝ

@[simp] theorem complexify_apply (f : ℝ →ᵇ ℝ) (v : ℝ) :
    complexify f v = (f v : ℂ) := rfl

@[simp] theorem realPart_apply (f : ℝ →ᵇ ℂ) (v : ℝ) : realPart f v = (f v).re := rfl

def complexVector (p : ℝ) (z : ℂ) (t : ℝ) :=
  ((↑(t ^ (p-1)) : ℂ) * Complex.exp (-(z*t))) • complexify (gaussian t)

def complexMap (p : ℝ) (z : ℂ) : ℝ →ᵇ ℂ := ∫ t in Ioi 0, complexVector p z t

theorem complex_meas (p : ℝ) (z : ℂ) :
    AEStronglyMeasurable (complexVector p z) (volume.restrict (Ioi 0)) := by
  have hm := gaussian_continuous.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hc : Measurable (fun t : ℝ => (↑(t ^ (p-1)) : ℂ) * Complex.exp (-(z*t))) := by fun_prop
  exact hc.aestronglyMeasurable.smul (complexify.continuous.comp_aestronglyMeasurable hm)

theorem complex_norm (ht : 0 < t) (p : ℝ) (z : ℂ) :
    ‖complexVector p z t‖ ≤ t ^ (p-1) * exp (-(z.re*t)) := by
  have hv : ‖complexify (gaussian t)‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro v
    rw [complexify_apply, Complex.norm_real]
    exact ((gaussian t).norm_coe_le_norm v).trans (gaussian_norm ht)
  rw [complexVector, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg ht.le _), Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_of_le_one_right (by positivity) hv

theorem complex_int (hp : 0 < p) (hz : 0 < z.re) :
    IntegrableOn (complexVector p z) (Ioi 0) := by
  refine (HeatKernel.laplace hp hz).1.mono' (complex_meas p z) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using complex_norm ht p z

theorem complex_deriv (ht : 0 < t) (p : ℝ) (z : ℂ) :
    HasDerivAt (fun x => complexVector p x t) (-complexVector (p+1) z t) z := by
  have hd := ((((hasDerivAt_id' z).mul_const (t:ℂ)).neg.cexp).const_mul
    (↑(t ^ (p-1)) : ℂ)).smul_const (complexify (gaussian t))
  unfold complexVector
  convert hd using 1
  simp only [add_sub_cancel_right, Pi.neg_apply, mul_neg, neg_smul, Real.rpow_sub_one ht.ne',
    Complex.ofReal_div]
  congr 2
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']

theorem complexMap_deriv (hp : 0 < p) (hz : 0 < z.re) :
    HasDerivAt (complexMap p) (-complexMap (p+1) z) z := by
  have hi := (HeatKernel.laplace (show 0 < p+1 by linarith) (half_pos hz)).1
  have hn : {u : ℂ | z.re/2 < u.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show z.re/2 < z.re by linarith))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := complexVector p) (F' := fun x t => -complexVector (p+1) x t)
    (bound := fun t : ℝ => t ^ (p+1-1) * exp (-(z.re/2*t)))
    hn (Eventually.of_forall (complex_meas p))
    (complex_int hp hz).integrable (complex_meas (p+1) z).neg
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ x ∈ {u : ℂ | z.re/2 < u.re},
      ‖-complexVector (p+1) x t‖ ≤ t ^ (p+1-1) * exp (-(z.re/2*t)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x hx
    rw [norm_neg]
    exact (complex_norm ht _ _).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hx) (le_of_lt ht))))
      (rpow_nonneg (le_of_lt ht) _))
  have he := (h hb hi.integrable (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x _
    exact complex_deriv ht _ _)).2
  rw [integral_neg] at he
  exact he

theorem complexMap_analytic (hp : 0 < p) :
    AnalyticOnNhd ℂ (complexMap p) {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  exact fun _ hz => (complexMap_deriv hp hz).differentiableAt.differentiableWithinAt

theorem real_restriction (hp : 0 < p) (hr : 0 < r) :
    realPart (complexMap p r) = laplaceMap p r := by
  rw [complexMap, ← realPart.integral_comp_comm
    (complex_int hp (show 0 < (r:ℂ).re from hr)).integrable, laplaceMap]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ext v
  simp only [realPart_apply, complexVector, smul_apply, complexify_apply, smul_eq_mul,
    laplaceVector, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.ofReal_re]

theorem laplaceMap_analytic (hp : 0 < p) : AnalyticOnNhd ℝ (laplaceMap p) (Ioi 0) := by
  intro x hx
  have hc := complexMap_analytic hp (x : ℂ) hx
  have hh : AnalyticAt ℝ (fun u : ℝ => realPart (complexMap p u)) x :=
    (realPart.analyticAt _).comp (hc.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
  exact hh.congr (by
    filter_upwards [Ioi_mem_nhds (show 0 < x from hx)] with r hr
    exact real_restriction hp hr)

/-- Analyticity in the full supremum norm, with no uniformity at κ = 0. -/
theorem Gmap_analytic (h1 : α < 1) : AnalyticOnNhd ℝ (Gmap α) (Ioi 0) := by
  intro κ hk
  have h := laplaceMap_analytic (s_pos h1) (κ^2) (sq_pos_of_pos (show 0 < κ from hk))
  have hs : AnalyticAt ℝ (fun y : ℝ => y^2) κ := by fun_prop
  exact (show AnalyticAt ℝ (fun _ : ℝ => A α) κ from analyticAt_const).smul (h.comp_of_eq hs rfl)

end Gsqg.FrozenKernel
